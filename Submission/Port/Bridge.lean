import Submission.Port.Sim
import Submission.Port.LowerConnect

/-! The compiler, its width threshold and its time coefficient precede
all input data and the actual word width. -/
namespace Port
open Word3.Ram

def overhead (d L : Nat) := 2000*(d+2)^2 + (L+210)

theorem charge (n d L t : Nat) :
    105+(fee ((n+2)^d) L*t + 50*(n+1))+2 ≤
      overhead d L * (t+n+1) * ((n+2).log2+2)^2 := by
  let B := (n+2)^d
  let q := ((n+2).log2+2)^2
  have hq : 1 ≤ q := Nat.pow_pos (Nat.succ_pos _)
  have e := Nat.pow_le_pow_left (log_bound n d) 2
  rw [Nat.mul_pow] at e
  have k : fee B L + 200 ≤ overhead d L * q := by
    have aux : L+210 ≤ (L+210)*q := Nat.le_mul_of_pos_right _ hq
    have h : 2000*(B.log2+2)^2 ≤ 2000*(d+2)^2*q := by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ e
    unfold overhead fee
    rw [Nat.add_mul]
    omega
  rw [Nat.mul_right_comm (overhead d L)]
  apply Nat.le_trans _ (Nat.mul_le_mul_right (t+n+1) k)
  change 105+(fee B L*t + 50*(n+1))+2 ≤ _
  rw [Nat.add_mul, Nat.mul_add (fee B L), Nat.mul_add (fee B L) t]
  omega

theorem bridge : Bridge := by
  intro c d _
  refine ⟨program (init ;; compile c ;; scan),2*d+10,overhead d c.size,?_⟩
  intro n x s t y _ hn p W hw T ht
  have h0 : Fits ((n+2)^d) (fun _ => 0) := fun _ => Nat.zero_le _
  apply run_program (p.safe h0) hn hw (Nat.le_trans (charge n d c.size t) ht)
  intro z h
  obtain ⟨f,q,l⟩ := simulate (I:=tape n x) rfl (by omega) (Nat.le_refl _) p
    (Nat.le_refl _) h0 h
  exact ⟨f,q.full,l⟩

end Port
