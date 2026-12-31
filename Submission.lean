/- Modified in December 2026 for Joseph Bebel with OpenAI Codex.
   State the new bound and its strict comparison with verifier issue 456.
   Derived from LamKappa's 3SUM word-RAM port at 58aadcbcb28a (Apache-2.0).
   See NOTICE and licenses/ for attribution and terms. -/
import Submission.EndStatement
import Submission.Port.Bridge
import Submission.Port.Rate

/- Original attribution from verifier submission 456

Deterministic 3SUM for Big O Speedrun. The word-machine simulation and
cost transfer in Submission.Port are a local AI-generated adaptation.

Based on Deterministic All-Target Integer 3SUM on the Word RAM via
Rectangular Tensor Rank, 3sum/word-ram/v2, maintained by Chang Xu
(LamKappa), https://github.com/LamKappa/research-results .
Submission.BOne and Submission.Word3 relocate that work and adapt proofs to
Lean 4.33.1. Submission.OAI includes adapted source dependencies from
https://github.com/openai/math commit d8a83e95f2784780115951f4e26343f0de305676.
Submission.EndStatement is the unchanged Anthropic statement in the verifier
at b0a16d49fa427cfc7384c96453fbe21d672ad418. Apache-2.0. See licenses/.
-/

/-!
# Deterministic integer 3SUM on the Big O Speedrun word RAM

The original all-target algorithm and the machine simulation come from
the LamKappa proof maintained by Chang Xu, verifier issue 456. The
eleven-position action, its conditional moments and the rebalanced
schedule are the changes for this version. The decision theorem uses
the unchanged challenge. See README.md and NOTICE for details.
-/

theorem Race.bound : EndStatement.ThreeSum.SolvedInTime
    ((199713609615199637 : Rat) / 109999999999999999) :=
  Port.solve Port.bridge

/-- Compare with the exact exponent claimed in verifier issue 456. -/
theorem Race.improves :
    ((199713609615199637 : Rat) / 109999999999999999) < (9079 : Rat) / 5000 := by
  decide +kernel

#print axioms Race.bound
#print axioms Race.improves
