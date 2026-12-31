/- Modified in December 2026 for Joseph Bebel with OpenAI Codex.
   Verify the conditional expectations for the eleven-position design.
   Derived from LamKappa's 3SUM word-RAM port at 58aadcbcb28a (Apache-2.0).
   See NOTICE and licenses/ for attribution and terms. -/
-- Adapted for Big O Speedrun from Word RAM 3SUM v2 (Apache-2.0). Relocated imports, Lean 4.33.1.
import Submission.BOne.Seven

/-!
# Local conditional moments

Each old mask is tested against all eleven rotations for the same tag
and against all 484 new masks for a changed tag. The negative weights
are cleared by 64 since every mask has at most six positions.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000
namespace BOne.Seven
open Finset

def tilt (pos : Bool) : Kind → ℕ :=
  if pos then byOrbit 10000000 6223077 3894945 2444333 1554710 1554710 1552562
  else byOrbit 10000000000000000 15247556192739240 23418552756593222 36159946750137095 56451625997040800 56451625997040800 56241264862530447

def num (same pos : Bool) : Kind → ℕ :=
  if same then
    if pos then byOrbit 37 57 73 81 89 89 81 else byOrbit 4 3 5 9 19 19 9
  else if pos then
    byOrbit 364586023907871643487873 1171722511403485830119099 312016378704815626835868 745777886619690237145989 293130185227041286561697 293130185227041286561697 293535847458905943372024
  else
    byOrbit 91536187694251058114027236724649 8164535594462159476240587514316069 483257932515348678863288402089541 13770951171404530310494014823331591 275654627004692519906199324550033 275654627004692519906199324550033 1264848765591480327731650658990863

def den (same pos : Bool) : Kind → ℕ :=
  if same then
    if pos then byOrbit 11 11 11 11 11 11 11 else byOrbit 11 11 22 44 88 88 44
  else if pos then
    byOrbit 88661563723517757500000 220699095196743086315931 46044255242279582931445 86687354416398932297299 27568603947318058552565 27568603947318058552565 27530514939542435323943
  else
    byOrbit 333784710488537440000000000000000 34607927680267979104206149300590080 2416087863320730056228953973689792 82073534029472995608527073074290240 2002035774253129820551224500802400 2002035774253129820551224500802400 9118058950400883928521574014011616

def scale (pos : Bool) : ℕ := if pos then 1 else 64
def weight (pos : Bool) (k : ℕ) := if pos then (2:ℕ)^k else 64/2^k

theorem den_pos (a b : Bool) (i : Kind) : 0 < den a b i := by
  revert a b i;decide +kernel

theorem tilt_pos (b : Bool) (i : Kind) : 0 < tilt b i := by
  revert b i;decide +kernel

theorem same_nat (p : Bool) (i : Kind) :
    (∑ r, weight p (dist i i r)) * den true p i = 11 * scale p * num true p i := by
  revert p i;decide +kernel

set_option maxHeartbeats 24000000 in
theorem changed_nat (p : Bool) (i : Kind) :
    (∑ j, ∑ r, per j * weight p (dist i j r) * tilt p j) * den false p i =
      width * scale p * num false p i * tilt p i := by
  revert p i;decide +kernel

theorem rotated (p : Bool) (a : Pattern) (r : S) :
    ∑ b : Pattern, per b.1 * weight p (cross a b r) * tilt p b.1 =
    ∑ j, ∑ v, per j * weight p (dist a.1 j v) * tilt p j := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => ?_
  exact Fintype.sum_equiv (Equiv.subLeft (r+a.2)) _ _ fun _ => rfl

theorem same (p : Bool) (a : Pattern) :
    (∑ r, weight p (cross a a r)) * den true p a.1 =
      11 * scale p * num true p a.1 := by
  simpa only [cross,add_sub_cancel_right] using same_nat p a.1

theorem changed (p : Bool) (a : Pattern) (r : S) :
    (∑ b : Pattern, per b.1 * weight p (cross a b r) * tilt p b.1) * den false p a.1 =
      width * scale p * num false p a.1 * tilt p a.1 := by
  rw [rotated]
  exact changed_nat p _

end BOne.Seven
