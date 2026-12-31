import Submission.Port.IR
import Submission.Port.Interface

/-! Negative cells below the fixed scratch file hold the simulated writable
array. Nonnegative cells are the unmodified official input, including
the implicit zero tail. This makes zero weights free only as initial data,
not as accesses. -/
namespace Port
open Word3.Ram

def cell (i : Nat) : Int := -100 - (i : Int)

structure Layout (I m : Store) (z : Mem) : Prop where
  jump : z (-1) = -1
  zero : z (-2) = 0
  unit : z (-3) = 1
  base : z (-99) = -100
  raw : ∀ i : Nat, z (i : Int) = I (i+1)
  work : ∀ i, z (cell i) = m i

variable {I m : Store} {z z' : Mem} {i j : Nat} {B M : Nat}

theorem Layout.keep (h : Layout I m z)
    (e : ∀ a, a ≤ -99 ∨ -3 ≤ a → z' a = z a) : Layout I m z' := by
  constructor
  · exact (e _ (by decide)).trans h.jump
  · exact (e _ (by decide)).trans h.zero
  · exact (e _ (by decide)).trans h.unit
  · exact (e _ (by decide)).trans h.base
  · exact fun i => (e _ (by omega)).trans (h.raw i)
  · exact fun i => (e _ (by unfold cell; omega)).trans (h.work i)

theorem Layout.temp (h : Layout I m z) {a : Int} (v : Int)
    (ha : -99 < a ∧ a < -3 := by decide) : Layout I m (put z a v) := by
  apply h.keep
  exact fun i hi => put_ne _ _ (by omega)

theorem Layout.write (h : Layout I m z) (j : Nat) (v : Int) :
    Layout I (set m j v) (put z (cell j) v) := by
  constructor
  · exact (put_ne _ _ (by unfold cell; omega)).trans h.jump
  · exact (put_ne _ _ (by unfold cell; omega)).trans h.zero
  · exact (put_ne _ _ (by unfold cell; omega)).trans h.unit
  · exact (put_ne _ _ (by unfold cell; omega)).trans h.base
  · intro i
    exact (put_ne _ _ (by unfold cell; omega)).trans (h.raw i)
  · intro i
    by_cases he : i = j
    · subst i; simp
    rw [put_ne _ _ (by unfold cell; omega),set_ne _ _ he,h.work]

theorem put_twice (z : Mem) (a x y : Int) : put (put z a x) a y = put z a y := by
  funext i
  by_cases h : i = a <;> simp [put,h]

def natural (a : Int) : Nat → Cmd
  | 0 => .sub a (-3) (-3)
  | n+1 => natural a n ;; .add a a (-3)

theorem natural_run (M : Nat) (z : Mem) (hu : z (-3) = 1) (a : Int) (ha : a ≠ -3)
    (n : Nat) : Runs M (natural a n) z (put z a n) (n+1) := by
  induction n with
  | zero =>
    have e : Runs M (.sub a (-3) (-3)) z (put z a (z (-3)-z (-3))) 1 := .sub
    simpa [natural] using e
  | succ n ih =>
    have e := ih.seq (Runs.add (i:=a) (j:=a) (k:=-3))
    rw [put_same, put_ne _ _ (Ne.symm ha), hu, put_twice] at e
    simpa [natural] using e

def literal (a v : Int) : Cmd :=
  if v < 0 then natural a v.natAbs ;; .sub a (-2) a else natural a v.natAbs

theorem literal_run (M : Nat) (z : Mem) (hu : z (-3) = 1) (hz : z (-2) = 0)
    (a v : Int) (ha : a < -3) : Runs M (literal a v) z (put z a v) (v.natAbs+2) := by
  have e := natural_run M z hu a (by omega) v.natAbs
  unfold literal
  split
  · have p := e.seq (Runs.sub (i:=a) (j:=-2) (k:=a))
    rw [put_same,put_ne _ _ (by omega : (-2:Int) ≠ a),hz,put_twice,
      show (0:Int) - v.natAbs = v by omega] at p
    exact p
  · rw [show (v.natAbs:Int) = v by omega] at e
    exact e.weaken (by omega)

def init : Cmd :=
  .one (-3) ;; .sub (-2) (-3) (-3) ;; .sub (-1) (-2) (-3) ;; literal (-99) (-100)

def rawMem (n : Nat) (x : Fin n → Int) : Mem := fun i =>
  if i < 0 then 0 else ((n : Int) :: List.ofFn x).getD i.toNat 0

theorem start (n M : Nat) (x : Fin n → Int) :
    ∃ z, Runs M init (rawMem n x) z 105 ∧ Layout (tape n x) (fun _ => 0) z := by
  let u := put (rawMem n x) (-3) 1
  let v := put u (-2) (u (-3)-u (-3))
  let w := put v (-1) (v (-2)-v (-3))
  have e := literal_run M w (by simp [w,v,u,put]) (by simp [w,v,put])
    (-99) (-100) (by decide)
  refine ⟨_,Runs.seq .one (.seq .sub (.seq .sub e)),?_⟩
  constructor
  · simp [w,v,u,put]
  · simp [w,v,u,put]
  · simp [w,v,u,put]
  · simp
  · intro i
    simp (disch := omega) [put,w,v,u,rawMem]
    cases i <;> simp [tape,List.getD] <;> omega
  · intro i
    simp [put,w,v,u,rawMem,cell]
    repeat (first | omega | split)

end Port
