import Submission.Port.Interface
import Submission.BOne.Contract

/-! The input of the decision task uses two equal length words, one value
array and zero weight arrays on the virtual B2 tape. Zero weights are
intentional. The integer in the first column of each row counts original
positions regardless of the signed sum in the second column. -/
set_option autoImplicit false

namespace Port.Rate

open Word3 BOne

def single {n : Nat} (x : Fin n → Int) : Single :=
  ⟨n, x, fun _ => 0, fun _ => 0⟩

theorem admissible {n κ : Nat} {x : Fin n → Int}
    (h : ∀ a ∈ List.ofFn x, a.natAbs ≤ n ^ κ) :
    Admissible (single x).input n (κ+1) 0 := by
  have hn (i : Fin n) : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have val (i : Fin n) : (x i).natAbs ≤ n ^ (κ+1) := by
    have m : x i ∈ List.ofFn x := List.mem_ofFn.mpr ⟨i, rfl⟩
    exact Nat.le_trans (h _ m) (Nat.pow_le_pow_right (hn i) (Nat.le_succ _))
  exact ⟨Nat.le_refl n, Nat.le_refl n, Nat.le_refl n, val, val,
    fun i => by change (-x i).natAbs ≤ _; rw [Int.natAbs_neg]; exact val i,
    fun _ => Nat.zero_le _, fun _ => Nat.zero_le _⟩

theorem pad_eq {n : Nat} (x : Fin n → Int) (i : Nat) :
    Instance.pad x i = (List.ofFn x).getD i 0 := by
  rw [List.getD_eq_getElem?_getD]
  by_cases hi : i < n
  · have h : i < (List.ofFn x).length := by simpa only [List.length_ofFn] using hi
    rw [List.getElem?_eq_getElem h, Option.getD_some, List.getElem_ofFn,
        Instance.pad, dif_pos hi]
  · have h : (List.ofFn x).length ≤ i := by rw [List.length_ofFn]; omega
    rw [List.getElem?_eq_none h, Option.getD_none, Instance.pad, dif_neg hi]

theorem decision {n : Nat} {x : Fin n → Int} {y : Ram.Store}
    (h : (single x).answers y) :
    (∃ k : Fin n, y (4*k.val) ≠ 0) ↔ EndStatement.ThreeSum.yes x := by
  constructor
  · rintro ⟨k,hk⟩
    have hn : (single x).triples k ≠ [] := by
      intro he
      apply hk
      rw [(h k).1, he]
      rfl
    have hs := (h k).2.2
    rw [if_neg hn] at hs
    obtain ⟨i,j,hm,_,_⟩ := hs
    obtain ⟨e,ij,ik,jk⟩ := ((single x).mem_triples k i j).mp hm
    exact ⟨i,j,k,ij,jk,ik,e⟩
  · rintro ⟨i,j,k,ij,jk,ik,e⟩
    have hm := ((single x).mem_triples k i j).mpr ⟨e,ij,ik,jk⟩
    refine ⟨k, ?_⟩
    rw [(h k).1]
    have pos := List.length_pos_of_mem hm
    omega

/-- The bound U is on the *same* trace as the answers. In particular U
is independent of the actual input values, word width, and trace length. -/
def Source (κ : Nat) (c : Ram.Code) (d : Nat) (U : Nat → Nat) : Prop :=
  ∀ (n : Nat) (x : Fin n → Int), Admissible (single x).input n (κ+1) 0 →
    ∃ (y : Ram.Store) (s t : Nat), s ≤ (n+2)^d ∧ 2+3*n ≤ (n+2)^d ∧
      Ram.Run (tape n x) (2+3*n) s ((n+2)^d) c Word3.zero y t ∧
      (single x).answers y ∧ t+n+1 ≤ U n

def clock (K : Nat) (U : Nat → Nat) (n : Nat) : Nat :=
  K * U n * ((n+2).log2+2)^2

theorem transfer (h : Bridge) (source :
    ∀ κ : Nat, ∃ (c : Ram.Code) (d : Nat) (U : Nat → Nat),
      0 < d ∧ Source κ c d U ∧
        ∀ K : Nat, EndStatement.BigO (clock K U) ((9079 : Rat) / 5000)) :
    EndStatement.ThreeSum.SolvedInTime ((9079 : Rat) / 5000) := by
  intro κ
  obtain ⟨c,d,U,hd,run,paid⟩ := source κ
  obtain ⟨P,b,K,sim⟩ := h c d hd
  refine ⟨P,b,clock K U,paid K,?_⟩
  intro n x hx W hw
  obtain ⟨y,s,t,hs,hr,exec,ans,cost⟩ := run n x (admissible (κ:=κ) (x:=x) hx)
  have enough : K*(t+n+1)*((n+2).log2+2)^2 ≤ clock K U n :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ cost)
  obtain ⟨v,out,e,q⟩ := sim n x s t y hs hr exec W hw _ enough
  exact ⟨v,out,e,q.trans (decision (x:=x) ans),True.intro⟩

set_option exponentiation.threshold 10000 in
theorem unpad {T : Nat → Nat} {D : Nat}
    (h : ∀ n : Nat, T n ^ 5000 ≤ D * (n+2)^9079) :
    EndStatement.BigO T ((9079 : Rat) / 5000) := by
  refine ⟨D * 2^9079, ?_⟩
  intro n hn
  have hd : ((9079 : Rat) / 5000).den = 5000 := by decide +kernel
  have hp : ((9079 : Rat) / 5000).num.toNat = 9079 := by decide +kernel
  rw [hd,hp]
  have le := Nat.pow_le_pow_left (show n+2 ≤ 2*n by omega) 9079
  have bound := Nat.le_trans (h n) (Nat.mul_le_mul_left D le)
  rw [Nat.mul_pow,←Nat.mul_assoc] at bound
  exact bound

set_option exponentiation.threshold 2100000 in
/-- The logarithmic allowance and normalization will be supplied by
B2's budget library. Keep the arithmetic abstract in z to avoid ever
expanding the large normalization constant. -/
theorem absorb (z : Nat → Nat) (fee top K C : Nat)
    (allowance : ∀ n : Nat, ((n+2).log2+2)^2 ≤ fee * z n)
    (normalize : ∀ {n a c u r i : Nat}, a ≤ c * z n ^ u → u*r ≤ 1000000*i →
      a^r ≤ c^r * top^i * (n+2)^i) :
    EndStatement.BigO (clock K (fun n => C * z n ^ 1815798)) ((9079 : Rat) / 5000) := by
  apply unpad (D := (K*C*fee)^5000 * top^9079)
  intro n
  have h : clock K (fun m => C * z m ^ 1815798) n ≤
      K*C*fee * z n ^ (1815798+1) := by
    have hlog := Nat.mul_le_mul_left (K * (C * z n ^ 1815798)) (allowance n)
    refine Nat.le_trans hlog (Nat.le_of_eq ?_)
    rw [Nat.pow_succ (z n) 1815798]
    ac_rfl
  exact normalize (r:=5000) (i:=9079) h (by decide +kernel)

end Port.Rate
