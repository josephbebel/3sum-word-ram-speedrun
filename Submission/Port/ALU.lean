import Submission.Port.Div
import Submission.Port.Layout

/-! Source arithmetic, with comparisons implemented by signed tests and
division by a two-level loop. The operands are captured before writing
the destination, including when the destination aliases an operand. -/
namespace Port
open Word3.Ram
set_option autoImplicit false

private def qr (d i j : Nat) (result : Int) : Cmd :=
  .add (-4) (cell i) (-2) ;;
  .add (-5) (cell j) (-2) ;;
  divCmd ;;
  .add (cell d) result (-2)

private def clearBit (d : Nat) : Cmd := .sub (cell d) (-2) (-2)

def alu (d : Nat) (op : Op) (i j : Nat) : Cmd :=
  match op with
  | .add => .add (cell d) (cell i) (cell j)
  | .sub => .sub (cell d) (cell i) (cell j)
  | .mul => .mul (cell d) (cell i) (cell j)
  | .div => qr d i j (-6)
  | .mod => qr d i j (-7)
  | .lt => .sub (-4) (cell i) (cell j) ;;
      .cond (-4) (.one (cell d)) (clearBit d)
  | .eq => .sub (-4) (cell i) (cell j) ;;
      .sub (-5) (cell j) (cell i) ;;
      .cond (-4) (clearBit d) (.cond (-5) (clearBit d) (.one (cell d)))

variable {I m : Store} {z : Mem} {B M : Nat}

private theorem clear_run (h : Layout I m z) (d : Nat) :
    ∃ y, Runs M (clearBit d) z y 1 ∧ Layout I (set m d 0) y := by
  refine ⟨_, .sub, ?_⟩
  rw [Int.sub_self]
  exact h.write d 0

private theorem qr_run (h : Layout I m z) (hp : 1 ≤ B) (hM : 100*B+100 ≤ M)
    (hf : Fits B m) (d i j : Nat) (result : Int) (v : Int)
    (he : (result = -6 ∧ v = Op.div.eval (m i) (m j)) ∨
      (result = -7 ∧ v = Op.mod.eval (m i) (m j))) :
    ∃ y, Runs M (qr d i j result) z y (2000*(B.log2+2)^2) ∧ Layout I (set m d v) y := by
  let a := put z (-4) (z (cell i) + z (-2))
  let b := put a (-5) (a (cell j) + a (-2))
  have ha : Layout I m a := h.temp _
  have hb : Layout I m b := ha.temp _
  have hbi : b (-4) = m i := by
    rw [show b (-4) = a (-4) from put_ne _ _ (by decide)]
    simp [a, h.work, h.zero]
  have hbj : b (-5) = m j := by simp [b, ha.work, ha.zero]
  obtain ⟨c, pc, hcq, hcr, frame⟩ := divRun hp hM hb.jump hb.zero hb.unit
    (by rw [hbi]; exact hf i) (by rw [hbj]; exact hf j)
  have hc := hb.keep frame
  have value : c result = v := by
    rw [hbi,hbj] at hcq hcr
    rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact hcq
    · exact hcr
  have hpow : 0 < (B.log2+2)^2 := Nat.pow_pos (Nat.succ_pos _)
  refine ⟨_, Runs.weaken (.seq .add (.seq .add (pc.seq .add))) (by omega), ?_⟩
  rw [value, hc.zero, Int.add_zero]
  exact hc.write d v

theorem alu_run (h : Layout I m z) (hp : 1 ≤ B) (hM : 100*B+100 ≤ M)
    (hf : Fits B m) (d : Nat) (op : Op) (i j : Nat) :
    ∃ y, Runs M (alu d op i j) z y (2000*(B.log2+2)^2) ∧
      Layout I (set m d (op.eval (m i) (m j))) y := by
  have hpow : 0 < (B.log2+2)^2 := Nat.pow_pos (Nat.succ_pos _)
  have hi := hf i
  have hj := hf j
  let a := put z (-4) (z (cell i) - z (cell j))
  have p1 : Runs M (.sub (-4) (cell i) (cell j)) z a 1 := .sub
  have ha : Layout I m a := h.temp _
  have hai : a (-4) = m i - m j := by simp [a,h.work]
  have guard : (a (-4)).natAbs ≤ M := by omega
  cases op with
  | add =>
    refine ⟨_, Runs.weaken .add (by omega), ?_⟩
    rw [h.work,h.work]
    exact h.write _ _
  | sub =>
    refine ⟨_, Runs.weaken .sub (by omega), ?_⟩
    rw [h.work,h.work]
    exact h.write _ _
  | mul =>
    refine ⟨_, Runs.weaken .mul (by omega), ?_⟩
    rw [h.work,h.work]
    exact h.write _ _
  | div => exact qr_run h hp hM hf d i j _ _ (.inl ⟨rfl,rfl⟩)
  | mod => exact qr_run h hp hM hf d i j _ _ (.inr ⟨rfl,rfl⟩)
  | lt =>
    by_cases hl : m i < m j
    · refine ⟨_, Runs.weaken (.seq p1 (.neg guard (by omega) .one)) (by omega), ?_⟩
      rw [Op.eval, if_pos hl]
      exact ha.write _ _
    · obtain ⟨y,p,hy⟩ := clear_run (M:=M) ha d
      refine ⟨y, Runs.weaken (.seq p1 (.nonneg guard (by omega) p hy.jump)) (by omega), ?_⟩
      rw [Op.eval, if_neg hl]
      exact hy
  | eq =>
    let b := put a (-5) (a (cell j) - a (cell i))
    have p2 : Runs M (.sub (-5) (cell j) (cell i)) a b 1 := .sub
    have hb : Layout I m b := ha.temp _
    have hbi : b (-4) = m i - m j := (put_ne _ _ (by decide)).trans hai
    have hbj : b (-5) = m j - m i := by simp [b,ha.work]
    have g : (b (-4)).natAbs ≤ M := by omega
    have g' : (b (-5)).natAbs ≤ M := by omega
    obtain ⟨y,p,hy⟩ := clear_run (M:=M) hb d
    by_cases hl : m i < m j
    · refine ⟨y, Runs.weaken (.seq p1 (.seq p2 (.neg g (by omega) p))) (by omega), ?_⟩
      rw [Op.eval, if_neg (by omega : m i ≠ m j)]
      exact hy
    by_cases hg : m j < m i
    · refine ⟨y, Runs.weaken (.seq p1 (.seq p2
        (.nonneg g (by omega) (.neg g' (by omega) p) hy.jump))) (by omega), ?_⟩
      rw [Op.eval, if_neg (by omega : m i ≠ m j)]
      exact hy
    have hw := hb.write d 1
    refine ⟨_, Runs.weaken (.seq p1 (.seq p2
      (.nonneg g (by omega) (.nonneg g' (by omega) .one hw.jump) hw.jump))) (by omega), ?_⟩
    rw [Op.eval, if_pos (by omega : m i = m j)]
    exact hw

end Port
