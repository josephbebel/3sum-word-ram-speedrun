/- Modified in December 2026 for Joseph Bebel with OpenAI Codex.
   Assemble the moments of the seven affine orbits for eleven positions.
   Derived from LamKappa's 3SUM word-RAM port at 58aadcbcb28a (Apache-2.0).
   See NOTICE and licenses/ for attribution and terms. -/
-- Adapted for Big O Speedrun from Word RAM 3SUM v2 (Apache-2.0). Relocated imports, Lean 4.33.1.
import Submission.BOne.MomentBounds
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-! From verified natural-number identities to the two local expected
rates. Both signs and both sorts of shift have the same histogram. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000
namespace BOne.Seven
open Finset
open scoped BigOperators

def base (p : Bool) : ℝ := if p then 2 else 1/2
theorem base_pos (p : Bool) : 0 < base p := by cases p <;> norm_num [base]

theorem weight_eq (p : Bool) (a b : Pattern) (r : S) :
    (weight p (cross a b r) : ℝ) = (scale p : ℝ) * (base p)^cross a b r := by
  cases p
  · have e : weight false (cross a b r) * 2^cross a b r = 64 :=
      Nat.div_mul_cancel (pow_dvd_pow 2 (num_le _ _ _) : 2^cross a b r ∣ 2^6)
    have w : (weight false (cross a b r):ℝ) * 2^cross a b r = 64 := by exact_mod_cast e
    rw [base,scale]
    simp only [Bool.false_eq_true,ite_false,Nat.cast_ofNat,div_pow,one_pow,←mul_div_assoc,
      mul_one]
    exact (eq_div_iff (by positivity)).mpr w
  · simp [weight,scale,base]

theorem same_avg (p : Bool) (a : Pattern) :
    (𝔼 r : S, base p^cross a a r) = rate true p a.1 := by
  have h : (∑ r, (weight p (cross a a r):ℝ)) * (den true p a.1:ℝ) =
      11 * (scale p:ℝ) * (num true p a.1:ℝ) := by exact_mod_cast same p a
  simp_rw [weight_eq,←mul_sum] at h
  rw [Fintype.expect_eq_sum_div_card,slots,rate]
  have hs : 0 < (scale p:ℝ) := by cases p <;>norm_num [scale]
  have hd : 0 < (den true p a.1:ℝ) := Nat.cast_pos.mpr (den_pos ..)
  rw [div_eq_div_iff (by positivity) hd.ne']
  apply mul_left_cancel₀ hs.ne'
  push_cast
  linear_combination h

theorem changed_avg (p : Bool) (a : Pattern) (r : S) :
    (∑ b : Pattern, (per b.1:ℝ)*base p^cross a b r * (tilt p b.1:ℝ)) =
       (width:ℝ) * rate false p a.1 * (tilt p a.1:ℝ) := by
  have h : (∑ b : Pattern, (per b.1:ℝ)*(weight p (cross a b r):ℝ) * (tilt p b.1:ℝ)) *
      (den false p a.1:ℝ) =
      (width:ℝ) * scale p * (num false p a.1:ℝ) * (tilt p a.1:ℝ) := by
    exact_mod_cast changed p a r
  have e (b : Pattern) : (per b.1:ℝ)*(weight p (cross a b r):ℝ)*(tilt p b.1:ℝ) =
      (scale p:ℝ) * (per b.1 * base p^cross a b r * tilt p b.1) := by
    rw [weight_eq]; ring
  simp_rw [e,←mul_sum] at h
  have hs : 0 < (scale p:ℝ) := by cases p <;>norm_num [scale]
  have hd : 0 < (den false p a.1:ℝ) := Nat.cast_pos.mpr (den_pos ..)
  unfold rate
  rw [← mul_div_assoc,div_mul_eq_mul_div,eq_div_iff hd.ne']
  apply mul_left_cancel₀ hs.ne'
  linear_combination h

theorem product_family (f : Kind → ℝ) :
    ∏ a : Pattern, f a.1 = (∏ i : Kind, f i)^11 := by
  rw [Fintype.prod_prod_type]
  simp only [prod_const,card_univ,slots,prod_pow]

theorem product_orbits (a b c d e f g : ℝ) :
    (∏ i : Kind, byOrbit a b c d e f g i) = a^5 * b^10 * c^10 * d^2 * e^10 * f^5 * g^2 := by
  simp [Kind, Fin.prod_univ_succ, byOrbit]
  ring

private def first : Kind → Kind := byOrbit 0 5 15 25 27 37 42

private theorem apply_first (f : Kind → ℝ) (i : Kind) :
    f (first i) = byOrbit (f 0) (f 5) (f 15) (f 25) (f 27) (f 37) (f 42) i := by
  fin_cases i <;> rfl

/-- Conditional moments are constant within each affine orbit. -/
theorem type_rate (u v : Bool) (i : Kind) :
    rate u v i ^ per i =
    byOrbit (rate u v 0 ^ 57503841650290)
      (rate u v 5 ^ 70001446817859)
      (rate u v 15 ^ 151699149772243)
      (rate u v 25 ^ 246812003643378)
      (rate u v 27 ^ 5993631296399)
      (rate u v 37 ^ 5993631296399)
      (rate u v 42 ^ 68001605894081) i := by
  have same : ∀ (a b : Bool) (j : Kind),
      num a b j = num a b (first j) ∧ den a b j = den a b (first j) ∧
        per j = per (first j) := by decide +kernel
  obtain ⟨hn, hd, hp⟩ := same u v i
  have hr : rate u v i = rate u v (first i) := by rw [rate, hn, hd]; rfl
  rw [hr, hp]
  exact apply_first (fun j => rate u v j ^ per j) i

theorem product_bound (u v : Bool) (k : ℕ) :
    (∏ i : Pattern, rate u v i.1 ^ counts k i) ≤
      ((2:ℝ)^exponent u v)^(11*k) := by
  have e : (∏ i : Pattern, rate u v i.1 ^ counts k i) =
      (rate u v 0 ^ 287519208251450 *
      rate u v 5 ^ 700014468178590 *
      rate u v 15 ^ 1516991497722430 *
      rate u v 25 ^ 493624007286756 *
      rate u v 27 ^ 59936312963990 *
      rate u v 37 ^ 29968156481995 *
      rate u v 42 ^ 136003211788162)^(11*k) := by
    simp only [counts, pow_mul, prod_pow]
    rw [product_family (fun i => rate u v i ^ per i)]
    simp_rw [type_rate, product_orbits]
    congr 1
    simp only [mul_pow, ←pow_mul]
  rw [e]
  exact pow_le_pow_left₀ (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (rate_nn ..) _)
      (pow_nonneg (rate_nn ..) _))
      (pow_nonneg (rate_nn ..) _))
      (pow_nonneg (rate_nn ..) _))
      (pow_nonneg (rate_nn ..) _))
      (pow_nonneg (rate_nn ..) _))
      (pow_nonneg (rate_nn ..) _)) (unit_rate u v) _

end BOne.Seven
