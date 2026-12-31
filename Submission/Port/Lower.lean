import Submission.Port.IR
import Submission.EndStatement

/-! Lower the structured commands to the verifier's flat word RAM.
All offsets are determined by the command tree. A branch on cell -1 is
used for each unconditional jump, under the explicit premise in Runs. -/
namespace Port
open EndStatement

namespace Lower

def width : Cmd → Nat
  | .skip => 0
  | .seq a b => width a + width b
  | .cond _ a b => 1 + width b + 1 + width a
  | .loop _ a => 2 + width a + 1
  | _ => 1

def emit : Cmd → Nat → List Instr
  | .one i, _ => [.one i]
  | .add i j k, _ => [.add i j k]
  | .sub i j k, _ => [.sub i j k]
  | .mul i j k, _ => [.mul i j k]
  | .load i j, _ => [.load i j]
  | .store i j, _ => [.store i j]
  | .skip, _ => []
  | .seq a b, pc => emit a pc ++ emit b (pc + width a)
  | .cond i a b, pc =>
      [.bltz i (pc+1+width b+1)] ++
        (emit b (pc+1) ++
          ([.bltz (-1) (pc+1+width b+1+width a)] ++ emit a (pc+1+width b+1)))
  | .loop i a, pc =>
      [.bltz i (pc+2)] ++
        ([.bltz (-1) (pc+2+width a+1)] ++ (emit a (pc+2) ++ [.bltz (-1) pc]))

@[simp] theorem length_emit (c : Cmd) (pc : Nat) : (emit c pc).length = width c := by
  induction c generalizing pc <;> simp_all [emit, width] <;> omega

/-- Code occurrence in the fixed global instruction list. -/
def Here (P : List Instr) (pc : Nat) (code : List Instr) : Prop :=
  ∃ l r : List Instr, l.length = pc ∧ P = l ++ (code ++ r)

variable {P a b : List Instr} {pc next target : Nat} {op : Instr}

theorem Here.left (h : Here P pc (a ++ b)) : Here P pc a := by
  obtain ⟨l,r,hl,rfl⟩ := h
  exact ⟨l,b ++ r,hl,by simp only [List.append_assoc]⟩

theorem Here.right (h : Here P pc (a ++ b)) : Here P (pc+a.length) b := by
  obtain ⟨l,r,hl,rfl⟩ := h
  exact ⟨l ++ a,r,by simp [hl],by simp only [List.append_assoc]⟩

theorem Here.after {c : Cmd} (h : Here P pc (emit c pc ++ b)) : Here P (pc+width c) b := by
  simpa only [length_emit] using h.right

theorem Here.read (h : Here P pc [op]) : P.getD pc .reject = op := by
  obtain ⟨l,r,rfl,rfl⟩ := h
  simp [List.getD]

def pack (W : Nat) (m : Mem) : Int → BitVec W := fun i => BitVec.ofInt W (m i)

theorem pack_put (W : Nat) (m : Mem) (i v : Int) :
    pack W (put m i v) = fun j => if j = i then BitVec.ofInt W v else pack W m j := by
  funext j
  simp only [pack, put]
  split <;> rfl

/-- There is a single path in P that takes at most t instructions.
The equation with arbitrary remaining fuel permits sequential composition. -/
def Moves (W : Nat) (P : List Instr) (pc next : Nat) (m x : Mem) (t : Nat) : Prop :=
  ∃ u ≤ t, ∀ k, exec P (k+u) pc (pack W m) = exec P k next (pack W x)

variable {W M t u : Nat} {m x y : Mem}

theorem Moves.trans (f : Moves W P pc next m x t) (g : Moves W P next target x y u) :
    Moves W P pc target m y (t+u) := by
  obtain ⟨i,hi,h⟩ := f
  obtain ⟨j,hj,g⟩ := g
  refine ⟨j+i, by omega, fun k => ?_⟩
  rw [← Nat.add_assoc, h, g]

theorem Moves.weaken (h : Moves W P pc next m x t) (hu : t ≤ u) :
    Moves W P pc next m x u := by
  obtain ⟨i,hi,h⟩ := h
  exact ⟨i, Nat.le_trans hi hu, h⟩

theorem read_signed (w : M < 2^(W-1)) (hw : 1 ≤ W) {z : Int} (h : z.natAbs ≤ M) :
    (BitVec.ofInt W z).toInt = z := by
  have hz : z.natAbs < 2^(W-1) := Nat.lt_of_le_of_lt h w
  have cast : ((2^(W-1) : Nat) : Int) = (2 : Int)^(W-1) := Int.natCast_pow 2 _
  apply BitVec.toInt_ofInt_eq_self hw <;> omega

theorem taken {i : Int} (w : M < 2^(W-1)) (hw : 1 ≤ W)
    (code : Here P pc [.bltz i target]) (h : (m i).natAbs ≤ M) (s : m i < 0) :
    Moves W P pc target m m 1 := by
  refine ⟨1, Nat.le_refl _, fun k => ?_⟩
  rw [exec, code.read]
  change exec P k (if (BitVec.ofInt W (m i)).toInt < 0 then target else pc+1) _ = _
  rw [read_signed w hw h, if_pos s]

theorem fall {i : Int} (w : M < 2^(W-1)) (hw : 1 ≤ W)
    (code : Here P pc [.bltz i target]) (h : (m i).natAbs ≤ M) (s : 0 ≤ m i) :
    Moves W P pc (pc+1) m m 1 := by
  refine ⟨1, Nat.le_refl _, fun k => ?_⟩
  rw [exec, code.read]
  change exec P k (if (BitVec.ofInt W (m i)).toInt < 0 then target else pc+1) _ = _
  rw [read_signed w hw h, if_neg (Int.not_lt.mpr s)]

theorem jump (hM : 1 ≤ M) (w : M < 2^(W-1)) (hw : 1 ≤ W)
    (code : Here P pc [.bltz (-1) target]) (j : m (-1) = -1) :
    Moves W P pc target m m 1 :=
  taken w hw code (by rw [j]; exact hM) (by rw [j]; decide)

theorem lower {c : Cmd} (r : Runs M c m y t)
    (hM : 1 ≤ M) (w : M < 2^(W-1)) (hw : 1 ≤ W) (code : Here P pc (emit c pc)) :
    Moves W P pc (pc+width c) m y t := by
  induction r generalizing pc with
  | one =>
    rw [emit] at code
    refine ⟨1, Nat.le_refl _, fun k => ?_⟩
    rw [exec, code.read, pack_put]
    rfl
  | sub =>
    rw [emit] at code
    refine ⟨1, Nat.le_refl _, fun k => ?_⟩
    rw [exec, code.read, pack_put]
    simp only [pack, width, Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.sub_eq_add_neg]
  | add | mul =>
    rw [emit] at code
    refine ⟨1, Nat.le_refl _, fun k => ?_⟩
    rw [exec, code.read, pack_put]
    simp only [pack, width, BitVec.ofInt_add, BitVec.ofInt_mul]
  | load h | store h =>
    rw [emit] at code
    refine ⟨1, Nat.le_refl _, fun k => ?_⟩
    rw [exec, code.read, pack_put]
    simp only [pack, width, read_signed w hw h]
  | skip => exact ⟨0, Nat.le_refl _, fun _ => rfl⟩
  | seq _ _ ih jh =>
    rw [emit] at code
    rw [width, ← Nat.add_assoc]
    exact (ih code.left).trans (jh code.after)
  | neg h s _ ih =>
    rw [emit] at code
    rw [width, ← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc]
    exact ((taken w hw code.left h s).trans (ih code.right.after.right)).weaken (by omega)
  | nonneg h s _ j ih =>
    rw [emit] at code
    rw [width, ← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc]
    exact (((fall w hw code.left h s).trans (ih code.right.left)).trans
      (jump hM w hw code.right.after.left j)).weaken (by omega)
  | stop h s j =>
    rw [emit] at code
    rw [width, ← Nat.add_assoc, ← Nat.add_assoc]
    exact (fall w hw code.left h s).trans (jump hM w hw code.right.left j)
  | next h s _ j _ ih jh =>
    have loop := jh code
    rw [emit] at code
    exact ((((taken w hw code.left h s).trans (ih code.right.right.left)).trans
      (jump hM w hw code.right.right.after j)).trans loop).weaken (by omega)
  | weaken _ h ih => exact (ih code).weaken h

end Lower

open Lower

def program (c : Cmd) : List Instr :=
  emit c 0 ++ [.bltz (-4) (width c+2), .reject, .accept]

theorem program_length (c : Cmd) : (program c).length = width c + 3 := by
  simp [program]

theorem execute {M W : Nat} {c : Cmd} {m y : Mem} {t T : Nat} (r : Runs M c m y t)
    (hM : 1 ≤ M) (w : M < 2^(W-1)) (hw : 1 ≤ W) (ho : (y (-4)).natAbs ≤ M)
    (ht : t+2 ≤ T) :
    ∃ out, EndStatement.exec (program c) T 0 (fun i => BitVec.ofInt W (m i)) =
      some (decide (y (-4)<0), out) := by
  have loc : Here (program c) 0 (emit c 0) := ⟨[], _, rfl, rfl⟩
  obtain ⟨u,hu,h⟩ := lower r hM w hw loc
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show u+2 ≤ T by omega)
  refine ⟨pack W y, ?_⟩
  change exec (program c) T 0 (pack W m) = _
  rw [show T = k+1+1+u by omega, h, Nat.zero_add]
  have last : Here (program c) (width c)
      ([.bltz (-4) (width c+2)] ++ ([.reject] ++ [.accept])) :=
    ⟨emit c 0, [], length_emit _ _, by simp [program]⟩
  have yes : (program c).getD (width c+2) .reject = .accept := last.right.right.read
  have no : (program c).getD (width c+1) .reject = .reject := last.right.left.read
  rw [exec, last.left.read]
  change exec (program c) (k+1) (if (BitVec.ofInt W (y (-4))).toInt < 0 then width c+2
    else width c+1) (pack W y) = _
  rw [read_signed w hw ho]
  by_cases s : y (-4) < 0
  · rw [if_pos s, exec, yes, decide_eq_true s]
  · rw [if_neg s, exec, no, decide_eq_false s]

end Port
