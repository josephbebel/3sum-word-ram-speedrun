/- Modified in December 2026 for Joseph Bebel with OpenAI Codex.
   Compare base-eleven group dimensions by monotonicity on the new grid.
   Derived from LamKappa's 3SUM word-RAM port at 58aadcbcb28a (Apache-2.0).
   See NOTICE and licenses/ for attribution and terms. -/
-- Adapted for Big O Speedrun from Word RAM 3SUM v2 (Apache-2.0). Relocated imports, Lean 4.33.1.
import Submission.BOne.Sizes

/-! Transport and integral rounding of the group split. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
namespace BOne.Seven
open BOne.Flag
open scoped Classical
variable {J p m k b : ℕ}

theorem tag_le (hp : 1 < p) (hl : tagBits ≤ digits p) (hJ : 0 < J)
    (h : 4*J ≤ length p m) :
    tagDim p m ≤ stride J (length p m)*J := by
  have hx : tagBits * length p m + 4 ≤ shiftBits * length p m := by
    calc
      _ ≤ (tagBits+1) * length p m := by
        rw [Nat.add_mul, one_mul]
        exact Nat.add_le_add_left (by omega) _
      _ ≤ _ := Nat.mul_le_mul_right _ (by decide)
  have e := (tag_range hp hl m).2.trans ((Nat.pow_le_pow_right (by decide : 0 < 2) hx).trans
    (space_range hJ h).1)
  rw [tag_card,space_card,←pow_mul,Nat.mul_comm] at e
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < (11:ℕ))).mp e

def split_space (hp : 1 < p) (hl : tagBits ≤ digits p) (hJ : 0 < J)
    (h : 4*J ≤ length p m) :
    Space J (length p m) ≃+ (Tags p m × Tail (Rem p m J)) :=
  (LinearEquiv.ofFinrankEq (R:=S) _ _ (by
    have ht := tag_le hp hl hJ h
    simp only [Space,Grid,Chunk,Tags,Tail,Rem,Module.finrank_pi_fintype,
      Module.finrank_prod,Module.finrank_self,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      smul_eq_mul,mul_one]
    rw [Nat.mul_comm J]
    omega)).toAddEquiv

theorem rem_cap (hp : 1 < p) (hl : tagBits ≤ digits p) (hJ : 0 < J)
    (h : 4*J ≤ length p m) :
    Fintype.card (Tail (Rem p m J)) ≤ 2^(6614704585756531*(11 * length p m)) := by
  have ht := (tag_range hp hl m).1
  have hg := (space_range hJ h).2
  have he := total_eq (split_space hp hl hJ h)
  rw [he] at hg
  let k := length p m
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=9005496263240650*k) (by decide : 0 < 2))
  refine ((Nat.mul_le_mul_right _ ht).trans hg).trans ?_
  rw [←pow_add]
  apply Nat.pow_le_pow_right (by decide)
  change (shiftBits+1)*k ≤ 9005496263240650*k + 6614704585756531*(11*k)
  rw [← Nat.mul_assoc 6614704585756531, ← Nat.add_mul]
  exact Nat.mul_le_mul_right _ (by decide)

theorem group_cap (hJ : 0 < J) (h : 4*J ≤ k) :
    Fintype.card (Space J k) ≤ 2^(7433386064232954*(11*k)) :=
  (space_range hJ h).2.trans (Nat.pow_le_pow_right (by decide) (by
    rw [← Nat.mul_assoc 7433386064232954]
    exact Nat.mul_le_mul_right _ (by decide)))

theorem discount (hJ : 0 < J) (h : 4*J ≤ k)
    (ratio : b*shiftBits = J*betaBits) :
    2^(betaBits*k) ≤ Fintype.card (Chunk J k)^b := by
  have he : Fintype.card (Chunk J k)^J = Fintype.card (Space J k) := by
    simp [Space,Grid]
  apply (Nat.pow_le_pow_iff_left hJ.ne').mp
  rw [←pow_mul _ b,Nat.mul_comm b J,pow_mul _ J,he]
  refine le_trans ?_ (Nat.pow_le_pow_left (space_range hJ h).1 b)
  rw [←pow_mul,←pow_mul]
  exact le_of_eq (congrArg (fun r => (2:ℕ)^r) (by
    calc
     _ = (J*betaBits)*k := by ring
     _ = _ := by rw [←ratio];ring))

theorem chunks_fit (hJ : 0 < J) (h : 4*J ≤ k)
    (ratio : b*shiftBits = J*betaBits) :
    Fintype.card (Chunk J k)^b ≤ (2:ℕ)^((betaBits+1)*k) := by
  have he : Fintype.card (Chunk J k)^J = Fintype.card (Space J k) := by
    simp [Space,Grid]
  apply (Nat.pow_le_pow_iff_left hJ.ne').mp
  rw [←pow_mul _ b,Nat.mul_comm b J,pow_mul _ J,he]
  refine le_trans (Nat.pow_le_pow_left (space_range hJ h).2 b) ?_
  rw [←pow_mul,←pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  have le : b ≤ J := by
    apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < shiftBits)
    rw [ratio]
    exact Nat.mul_le_mul_left _ (by decide)
  calc
    _ = (b * shiftBits + b) * k := by ring
    _ ≤ (J * betaBits + J) * k := Nat.mul_le_mul_right _ (Nat.add_le_add ratio.le le)
    _ = _ := by ring

end BOne.Seven
