import Submission.Port.Step

/-! In a loop the first test is prepared on entry. Its recomputation
belongs to the body, so the back edge of the target returns to a branch.
The split trace below keeps that distinction even for nested loops. -/
namespace Port
open Word3.Ram

def front : Code → Cmd
  | .loop i _ => mark i
  | _ => .skip

def rest : Code → Cmd
  | .skip => .skip
  | .atom a => translate a
  | .seq a b => (front a ;; rest a) ;; (front b ;; rest b)
  | .test i a b => mark i ;; .cond (-4) (front b ;; rest b) (front a ;; rest a)
  | .loop i a => .loop (-4) ((front a ;; rest a) ;; mark i)

def compile (c : Code) := front c ;; rest c

def Trace (M : Nat) (c : Code) (z y : Mem) (T : Nat) :=
  ∃ w p q, Runs M (front c) z w p ∧ w (-1) = -1 ∧ Runs M (rest c) w y q ∧ p+q ≤ T

variable {I m x y : Store} {z f : Mem} {B M L s r t : Nat} {c : Code}

theorem Trace.full (e : Trace M c z f t) : Runs M (compile c) z f t := by
  obtain ⟨w,p,q,a,_,b,l⟩ := e
  exact (a.seq b).weaken l

theorem Trace.plain (h : Layout I m z) (hv : front c = .skip)
    (e : Runs M (rest c) z f t) : Trace M c z f t :=
  ⟨z,0,t,hv.symm ▸ (Runs.skip (M:=M) (m:=z)),h.jump,e,by omega⟩

set_option maxHeartbeats 800000 in
theorem simulate (head : I 0 = I 1) (hp : 1 ≤ B) (hM : 100*B+100 ≤ M)
    (p : Run I r s B c m y t) (hl : c.size ≤ L) (hm : Fits B m) (hz : Layout I m z) :
    ∃ f, Trace M c z f (fee B L*t) ∧ Layout I y f := by
  have cost : 10 ≤ fee B L := by unfold fee;omega
  induction p generalizing z with
  | skip => exact ⟨_,Trace.plain hz rfl (Runs.weaken .skip (Nat.zero_le _)),hz⟩
  | @atom m a ha _ =>
    simp only [Code.size] at hl
    obtain ⟨f,p,l⟩ := atom_run hz head hp hM hm a ha (by omega : a.size ≤ L)
    exact ⟨_,Trace.plain hz rfl (p.weaken (by omega)),l⟩
  | @seq a b m x y t u p q ih jh =>
    simp only [Code.size] at hl
    obtain ⟨v,g,l⟩ := ih (by omega) hm hz
    obtain ⟨w,g',l'⟩ := jh (by omega) (p.safe hm) l
    refine ⟨_,Trace.plain hz rfl ((g.full.seq g'.full).weaken ?_),l'⟩
    rw [Nat.mul_add,Nat.mul_add]
    omega
  | @test i a b m x t _ p ih =>
    simp only [Code.size] at hl
    obtain ⟨v,e,l,g,k⟩ := mark_run hz hM hm i
    have he : (if m i = 0 then a else b).size ≤ L := by split <;> omega
    obtain ⟨w,f',l'⟩ := ih he hm l
    have step : Runs M (.cond (-4) (compile b) (compile a)) v w (fee B L*t+2) := by
      by_cases h : m i = 0
      · rw [if_pos h] at f'
        exact .nonneg g (by omega) f'.full l'.jump
      · rw [if_neg h] at f'
        exact .neg g (k.mpr h) f'.full
    refine ⟨_,Trace.plain hz rfl ((e.seq step).weaken ?_),l'⟩
    rw [Nat.mul_add]
    omega
  | @stop i a m _ zero =>
    obtain ⟨v,e,l,g,k⟩ := mark_run hz hM hm i
    exact ⟨v,⟨_,3,2,e,l.jump,.stop g (by omega) l.jump,by omega⟩,l⟩
  | @next i a m x y t u _ nz p q ih jh =>
    obtain ⟨v,e,l,g,k⟩ := mark_run hz hM hm i
    have small : a.size ≤ L := by simp only [Code.size] at hl;omega
    obtain ⟨w,rw',lw⟩ := ih small hm l
    obtain ⟨f,⟨u',j,b,rj,ju,rb,hb⟩,lf⟩ := jh hl (p.safe hm) lw
    refine ⟨f,⟨_,3,_,e,l.jump,.next g (k.mpr nz) (rw'.full.seq rj) ju rb,?_⟩,lf⟩
    rw [Nat.mul_add,Nat.mul_add]
    omega

end Port
