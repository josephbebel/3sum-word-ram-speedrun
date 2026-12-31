import Std

/-! The simulation budgets are set by the key domain and the source trace.
They do not increase when the machine is given a larger word width. -/
namespace Port

theorem width_bound {d n W : Nat} (hw : (2*d+10)*(n.log2+1) ≤ W) :
    100*(n+2)^d+100 < 2^(W-1) := by
  have small : n+2 ≤ 2^(2*(n.log2+1)) := by
    rw [Nat.two_mul, Nat.pow_add]
    have h := Nat.lt_log2_self (n:=n)
    have h2 : 2 ≤ 2^(n.log2+1) := Nat.le_trans (Nat.le_refl (2^1))
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
    exact Nat.le_trans (by omega : n+2 ≤ 2*2^(n.log2+1)) (Nat.mul_le_mul_right _ h2)
  have scaled := Nat.pow_le_pow_left small d
  rw [← Nat.pow_mul, Nat.mul_right_comm] at scaled
  have pos : 1 ≤ (n+2)^d := Nat.pow_pos (by omega)
  have idx : 8 + 2*d*(n.log2+1) ≤ W-1 := by
    rw [Nat.add_mul] at hw
    omega
  apply Nat.lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide : 0 < 2) idx)
  rw [Nat.pow_add]
  apply Nat.lt_of_lt_of_le _ (Nat.mul_le_mul_left (2^8) scaled)
  omega

theorem log_bound (n d : Nat) :
    ((n+2)^d).log2+2 ≤ (d+2)*((n+2).log2+2) := by
  by_cases hd : d = 0
  · subst d
    rw [Nat.pow_zero, show Nat.log2 1 = 0 by decide]
    omega
  have h := Nat.pow_lt_pow_left (Nat.lt_log2_self (n:=n+2)) hd
  rw [← Nat.pow_mul, Nat.mul_comm _ d,
    ← Nat.log2_lt (Nat.ne_of_gt (Nat.pow_pos (by omega : 0 < n+2)))] at h
  rw [Nat.add_mul, Nat.mul_add d]
  rw [Nat.mul_add d] at h
  omega

end Port
