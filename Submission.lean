import Submission.EndStatement
import Submission.Port.Bridge
import Submission.Port.Rate

/-!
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

theorem Race.bound : EndStatement.ThreeSum.SolvedInTime ((9079 : Rat) / 5000) :=
  Port.solve Port.bridge
