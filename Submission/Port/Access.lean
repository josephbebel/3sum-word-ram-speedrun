import Submission.Port.Layout

/-! An input address zero reads physical address zero. Every other input
address reads its predecessor. Dynamic work addresses use base minus offset. -/
namespace Port
open Word3.Ram
variable {I m : Store} {z : Mem} {B M : Nat}

def readInput (d i : Nat) : Cmd :=
  .sub (-4) (cell i) (-3) ;;
  .cond (-4) (.add (cell d) 0 (-2)) (.load (cell d) (-4))

theorem input_run (h : Layout I m z) (head : I 0 = I 1)
    (hM : 100*B+100 ≤ M) (hf : Fits B m) (d i : Nat) (hi : 0 ≤ m i) :
    ∃ y, Runs M (readInput d i) z y 4 ∧ Layout I (set m d (I (m i).toNat)) y := by
  let a := put z (-4) (z (cell i)-z (-3))
  have e : Runs M (.sub (-4) (cell i) (-3)) z a 1 := .sub
  have l : Layout I m a := h.temp _
  have ra : a (-4) = m i-1 := by simp [a,h.work,h.unit]
  have q : (a (-4)).natAbs ≤ M := by have := hf i; omega
  by_cases hi0 : m i = 0
  · have p := e.seq (Runs.neg (b:=.load (cell d) (-4)) q (by omega)
      (Runs.add (i:=cell d) (j:=0) (k:=-2)))
    have v : a 0 + a (-2) = I (m i).toNat := by
      simpa [l.zero,hi0,head] using l.raw 0
    rw [v] at p
    exact ⟨_,p,l.write _ _⟩
  · have v : a (a (-4)) = I (m i).toNat := by
      have r := l.raw ((m i).toNat-1)
      rw [show (((m i).toNat-1 : Nat):Int) = a (-4) by omega,
          show (m i).toNat-1+1 = (m i).toNat by omega] at r
      exact r
    have r := l.write d (a (a (-4)))
    have p := e.seq (Runs.nonneg (a:=.add (cell d) 0 (-2)) q (by omega)
      (Runs.load (i:=cell d) q) r.jump)
    rw [v] at p
    exact ⟨_,p,l.write _ _⟩

def loadWork (d i : Nat) : Cmd :=
  .sub (-4) (-99) (cell i) ;; .load (cell d) (-4)

def storeWork (i j : Nat) : Cmd :=
  .sub (-4) (-99) (cell i) ;; .store (-4) (cell j)

theorem ptr (h : Layout I m z) (hM : 100*B+100 ≤ M) (hf : Fits B m)
    (i : Nat) (hi : 0 ≤ m i) :
    ∃ a, Runs M (.sub (-4) (-99) (cell i)) z a 1 ∧ Layout I m a ∧
        a (-4) = cell (m i).toNat ∧ (a (-4)).natAbs ≤ M := by
  let a := put z (-4) (z (-99)-z (cell i))
  have r : a (-4) = -100 - m i := by simp [a,h.base,h.work]
  have := hf i
  exact ⟨a,.sub,h.temp _,by unfold cell;omega,by omega⟩

theorem load_run (h : Layout I m z) (hM : 100*B+100 ≤ M)
    (hf : Fits B m) (d i : Nat) (hi : 0 ≤ m i) :
    ∃ y, Runs M (loadWork d i) z y 2 ∧ Layout I (set m d (m (m i).toNat)) y := by
  obtain ⟨a,e,l,r,q⟩ := ptr h hM hf i hi
  have p := e.seq (Runs.load (i:=cell d) q)
  rw [r,l.work] at p
  exact ⟨_,p,l.write _ _⟩

theorem store_run (h : Layout I m z) (hM : 100*B+100 ≤ M)
    (hf : Fits B m) (i j : Nat) (hi : 0 ≤ m i) :
    ∃ y, Runs M (storeWork i j) z y 2 ∧ Layout I (set m (m i).toNat (m j)) y := by
  obtain ⟨a,e,l,r,q⟩ := ptr h hM hf i hi
  have p := e.seq (Runs.store (j:=cell j) q)
  rw [r,l.work] at p
  exact ⟨_,p,l.write _ _⟩

end Port
