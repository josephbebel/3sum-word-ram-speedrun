import Submission.Port.Access
import Submission.Port.ALU

/-! Constant literals are fixed parts of a source program. Their generation
uses repeated unit additions, with a coefficient set by the entire program. -/
namespace Port
open Word3.Ram

def translate : Instr → Cmd
  | .const d v => literal (cell d) v
  | .copy d i => .add (cell d) (cell i) (-2)
  | .input d i => readInput d i
  | .load d i => loadWork d i
  | .store i j => storeWork i j
  | .bin d op i j => alu d op i j

def fee (B L : Nat) := 2000*(B.log2+2)^2 + L + 10

variable {I m : Store} {z : Mem} {B M L s r : Nat}

theorem atom_run (h : Layout I m z) (head : I 0 = I 1)
    (hp : 1 ≤ B) (hM : 100*B+100 ≤ M) (hf : Fits B m)
    (a : Instr) (ha : a.access s r m) (hl : a.size ≤ L) :
    ∃ y, Runs M (translate a) z y (fee B L) ∧ Layout I (a.step I m) y := by
  unfold fee
  cases a with
  | const d v =>
    have p := literal_run M z h.unit h.zero (cell d) v (by unfold cell;omega)
    simp only [Instr.size] at hl
    exact ⟨_,p.weaken (by omega),h.write _ _⟩
  | copy d i =>
    have p : Runs M (.add (cell d) (cell i) (-2)) z
        (put z (cell d) (z (cell i)+z (-2))) 1 := .add
    rw [h.work,h.zero,Int.add_zero] at p
    exact ⟨_,p.weaken (by omega),h.write _ _⟩
  | input d i =>
    obtain ⟨y,p,l⟩ := input_run h head hM hf d i ha.2.2.1
    exact ⟨y,p.weaken (by omega),l⟩
  | load d i =>
    obtain ⟨y,p,l⟩ := load_run h hM hf d i ha.2.2.1
    exact ⟨y,p.weaken (by omega),l⟩
  | store i j =>
    obtain ⟨y,p,l⟩ := store_run h hM hf i j ha.2.2.1
    exact ⟨y,p.weaken (by omega),l⟩
  | bin d op i j =>
    obtain ⟨y,p,l⟩ := alu_run h hp hM hf d op i j
    exact ⟨y,p.weaken (by omega),l⟩

/-- Produce a negative word exactly for a nonzero condition, without
assuming a nonnegative source guard. -/
def mark (i : Nat) : Cmd :=
  .cond (cell i) (.add (-4) (cell i) (-2)) (.sub (-4) (-2) (cell i))

theorem mark_run (h : Layout I m z) (hM : 100*B+100 ≤ M) (hf : Fits B m)
    (i : Nat) : ∃ y, Runs M (mark i) z y 3 ∧ Layout I m y ∧
    (y (-4)).natAbs ≤ M ∧ (y (-4) < 0 ↔ m i ≠ 0) := by
  have hx := hf i
  have g : (z (cell i)).natAbs ≤ M := by rw [h.work];omega
  by_cases hi : m i < 0
  · refine ⟨_,.neg g (by rw [h.work];omega) .add,h.temp _,?_⟩
    rw [put_same,h.work,h.zero]
    omega
  · have hh : Layout I m (put z (-4) (z (-2)-z (cell i))) := h.temp _
    refine ⟨_,.nonneg g (by rw [h.work];omega) .sub hh.jump,hh,?_⟩
    rw [put_same,h.work,h.zero]
    omega

end Port
