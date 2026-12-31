/- Modified in December 2026 for Joseph Bebel with OpenAI Codex.
   Replace the mask design and verify the exact block dimensions.
   Derived from LamKappa's 3SUM word-RAM port at 58aadcbcb28a (Apache-2.0).
   See NOTICE and licenses/ for attribution and terms. -/
-- Adapted for Big O Speedrun from Word RAM 3SUM v2 (Apache-2.0). Relocated imports, Lean 4.33.1.
import Submission.Word3.OrbitBits
import Submission.Word3.OrbitHistogram
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Image
import Mathlib.Tactic.Abel

/-!
# Eleven positions and seven affine orbits of masks

The upstream namespace `BOne.Seven` is retained for compatibility.
Each `Kind` is a representative modulo translation in ℤ/11ℤ. Translating
these 44 representatives gives all 484 masks. The seven classes are
the affine images of the seeds 3, 11, 39, 151, 111, 559, 183, read with
the lowest bit at position zero. Only the explicit masks and their
checked moments enter the theorem. A multiplicity counts copies of an
individual mask. The common rate denominator before rounding is 220 × 10¹⁵.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000
namespace BOne.Seven
open Word3.Orbit Finset
abbrev S := ZMod 11
abbrev Kind := Fin 44
abbrev Pattern := Kind × S

/-- Assign the seven orbit values to the cyclic representatives. -/
def byOrbit {α : Type} (a b c d e f g : α) (i : Kind) : α :=
  ![a, a, a, a, a, b, b, b, b, b, b, b, b, b, b,
    c, c, c, c, c, c, c, c, c, c, d, d, e, e, e,
    e, e, e, e, e, e, e, f, f, f, f, f, g, g] i

/-- Representatives in the order used for the moment and cardinality checks. -/
def rep : Kind → Finset S :=
  ![{0,1}, {0,2}, {0,3}, {0,4},
    {0,5}, {0,1,3}, {0,2,3}, {0,1,4},
    {0,3,4}, {0,1,5}, {0,2,5}, {0,3,5},
    {0,4,5}, {0,2,6}, {0,4,6}, {0,1,2,5},
    {0,1,3,5}, {0,2,4,5}, {0,3,4,5}, {0,2,3,6},
    {0,1,4,6}, {0,3,4,6}, {0,2,5,6}, {0,1,3,7},
    {0,2,3,7}, {0,1,2,4,7}, {0,3,5,6,7}, {0,1,2,3,5,6},
    {0,1,3,4,5,6}, {0,1,2,3,5,7}, {0,1,3,4,5,7}, {0,2,3,4,6,7},
    {0,2,4,5,6,7}, {0,1,3,4,6,8}, {0,1,2,5,6,8}, {0,1,2,5,7,8},
    {0,2,4,5,7,8}, {0,1,2,4,5,6}, {0,2,3,4,5,7}, {0,1,3,4,6,7},
    {0,1,2,3,6,8}, {0,1,3,5,7,8}, {0,1,2,4,5,7}, {0,2,3,5,6,7}]

def shift (r : S) (a : Finset S) := a.image (fun i => r+i)
def cells (p : Pattern) := shift p.2 (rep p.1)
def per : Kind → ℕ := byOrbit 57503841650290 70001446817859 151699149772243 246812003643378 5993631296399 5993631296399 68001605894081
def counts (k : ℕ) (i : Pattern) := per i.1*k
def dist (a b : Kind) (r : S) : ℕ := (rep b \ shift r (rep a)).card
def cross (a b : Pattern) (r : S) : ℕ := dist a.1 b.1 (r + a.2 - b.2)
abbrev width : ℕ := 35464625489407103
abbrev size : ℕ := 138232753293437572
abbrev bits : ℕ := 390110880383478133
abbrev unit : ℕ := 220000000000000000

theorem slots : Fintype.card S = 11 := ZMod.card _
theorem masks : Fintype.card Pattern = 484 := by rw [Fintype.card_prod,slots,Fintype.card_fin]
theorem rep_size (a : Kind) : (rep a).card = byOrbit 2 3 4 5 6 6 6 a := by
  revert a;decide +kernel

theorem card_shift (r : S) (a : Finset S) : (shift r a).card = a.card :=
  card_image_of_injective _ (add_right_injective r)

theorem mem_shift (r x : S) (a : Finset S) : x ∈ shift r a ↔ x-r ∈ a := by
  rw [shift,mem_image]
  constructor
  · rintro ⟨y,h,rfl⟩
    simpa using h
  · intro h
    exact ⟨x-r,h,by abel⟩

theorem cross_dist (a b : Pattern) (r : S) :
    (cells b \ shift r (cells a)).card = cross a b r := by
  rw [cross,dist]
  conv_rhs => rw [←card_shift b.2]
  congr 1
  ext i
  simp only [cells,mem_sdiff,mem_shift]
  rw [show i-b.2-(r+a.2-b.2) = i-r-a.2 by abel]

theorem num_le (a b : Kind) (r : S) : dist a b r ≤ 6 := by
  apply (card_le_card (sdiff_subset (s:=rep b) (t:=shift r (rep a)))).trans
  revert b;decide +kernel

theorem cross_zero (a : Pattern) : cross a a 0 = 0 := by
  simp [cross,dist,shift]

theorem card_cells (p : Pattern) : (cells p).card = byOrbit 2 3 4 5 6 6 6 p.1 := by
  rw [cells,card_shift,rep_size]

theorem per_pos (a : Kind) : 0 < per a := by revert a;decide +kernel
theorem count_pos {k : ℕ} (hk : 0 < k) (a : Pattern) : 0 < counts k a :=
  Nat.mul_pos (per_pos a.1) hk

theorem count_sum (k : ℕ) : ∑ i, counts k i = width*k := by
  simp only [counts,← sum_mul]
  exact congrArg (fun n => n*k) (by decide +kernel)

theorem sources (k : ℕ) : ∑ i, counts k i * (cells i).card = size*k := by
  simp_rw [counts,card_cells,mul_right_comm _ k,←sum_mul]
  exact congrArg (fun n => n*k) (by decide +kernel)

theorem integral :
    width * 11 = bits ∧ size = 138232753293437572 ∧ bits - size = 251878127090040561 := by decide

end BOne.Seven
