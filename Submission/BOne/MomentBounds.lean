/- Modified in December 2026 for Joseph Bebel with OpenAI Codex.
   Check the two signs for both displacement cases by dyadic arithmetic.
   Derived from LamKappa's 3SUM word-RAM port at 58aadcbcb28a (Apache-2.0).
   See NOTICE and licenses/ for attribution and terms. -/
-- Adapted for Big O Speedrun from Word RAM 3SUM v2 (Apache-2.0). Relocated imports, Lean 4.33.1.
import Submission.BOne.Dyadic
import Submission.BOne.LocalMoments

/-!
# The four product inequalities

A single factor is used for each affine class. Each exponent is the
number of representatives of that class times the multiplicity per
mask. The full product repeats this certificate once per rotation
and once per block. Dyadic rounding is upward throughout.
-/
set_option maxRecDepth 16384
set_option maxHeartbeats 2500000
set_option autoImplicit false
set_option exponentiation.threshold 2000000
namespace BOne.Seven

def exponent (same pos : Bool) : ℤ :=
  if same then (if pos then 8391371790568891 else -6614704585756531)
  else (if pos then 8763790242748777 else -7433386064232954)

def cap (u v : Bool) (i : Kind) (n : ℕ) : Dyad :=
  (Dyad.frac (num u v i) (den u v i)).power 60 n

def combined (u v : Bool) :=
  ((((((cap u v 0 287519208251450).mul (cap u v 5 700014468178590)).mul
    (cap u v 15 1516991497722430)).mul
    (cap u v 25 493624007286756)).mul
    (cap u v 27 59936312963990)).mul
    (cap u v 37 29968156481995)).mul
    (cap u v 42 136003211788162)

set_option maxHeartbeats 4000000 in
theorem checked (u v : Bool) : (combined u v).passes (exponent u v) = true := by
  revert u v;decide +kernel

noncomputable def rate (u v : Bool) (i : Kind) : ℝ :=
  (num u v i : ℝ) / (den u v i : ℝ)

theorem rate_nn (u v : Bool) (i : Kind) : 0 ≤ rate u v i := by
  unfold rate;positivity

theorem cap_le (u v : Bool) (i : Kind) {n : ℕ} (hn : n < 2^60) :
    rate u v i ^ n ≤ (cap u v i n).val :=
  (pow_le_pow_left₀ (rate_nn ..) (Dyad.frac_le _ _ (den_pos ..)) n).trans (Dyad.pow_le _ _ _ hn)

theorem joint {x y : ℝ} {a b : Dyad} (hx : 0 ≤ x) (xa : x ≤ a.val) (yb : y ≤ b.val) :
    x * y ≤ (a.mul b).val :=
  (mul_le_mul_of_nonneg_left yb hx).trans
    ((mul_le_mul_of_nonneg_right xa b.val_nn).trans (a.mul_le b))

theorem unit_rate (u v : Bool) :
    rate u v 0 ^ 287519208251450 *
      rate u v 5 ^ 700014468178590 *
      rate u v 15 ^ 1516991497722430 *
      rate u v 25 ^ 493624007286756 *
      rate u v 27 ^ 59936312963990 *
      rate u v 37 ^ 29968156481995 *
      rate u v 42 ^ 136003211788162 ≤ (2:ℝ)^exponent u v := by
  have h (i : Kind) (n : ℕ) := pow_nonneg (rate_nn u v i) n
  refine le_trans ?_ (Dyad.certified _ _ (checked u v))
  unfold combined
  exact joint (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (h ..) (h ..)) (h ..)) (h ..)) (h ..)) (h ..))
    (joint (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (h ..) (h ..)) (h ..)) (h ..)) (h ..))
      (joint (mul_nonneg (mul_nonneg (mul_nonneg (h ..) (h ..)) (h ..)) (h ..))
        (joint (mul_nonneg (mul_nonneg (h ..) (h ..)) (h ..))
          (joint (mul_nonneg (h ..) (h ..))
            (joint (h ..) (cap_le u v 0 (by decide)) (cap_le u v 5 (by decide))) (cap_le u v 15 (by decide))) (cap_le u v 25 (by decide))) (cap_le u v 27 (by decide))) (cap_le u v 37 (by decide))) (cap_le u v 42 (by decide))

end BOne.Seven
