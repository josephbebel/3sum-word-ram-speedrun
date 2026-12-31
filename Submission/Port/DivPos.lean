import Submission.Port.IR

/-! A quotient digit is selected by doubling both its weight and its value
until the next double exceeds the remaining dividend. The outer loop
halves the remaining dividend, so a stack of doubles is unnecessary. -/
namespace Port.Division

set_option autoImplicit false
set_option maxHeartbeats 1000000

def Keeps (a : Int) (m y : Mem) : Prop :=
  ∀ i, i ≤ -99 ∨ a < i → y i = m i

theorem Keeps.refl (a : Int) (m : Mem) : Keeps a m m := fun _ _ => rfl

theorem Keeps.trans {a : Int} {m x y : Mem} (h : Keeps a m x) (k : Keeps a x y) :
    Keeps a m y := fun i hi => (k i hi).trans (h i hi)

theorem Keeps.mono {a b : Int} {m y : Mem} (h : Keeps a m y) (hab : a ≤ b) :
    Keeps b m y := fun i hi => h i (by omega)

theorem Keeps.update {a i v : Int} {m x : Mem}
    (lo : -99 < i) (hi : i ≤ a) (h : Keeps a m x) : Keeps a m (put x i v) := by
  intro j hj
  exact (put_ne x v (by omega)).trans (h j hj)

/-- Digits k = d*t and t use registers -10 and -11. Register -12
is negative exactly when the doubled digit still fits. -/
def double : Cmd :=
  .add (-10) (-10) (-10) ;;
  .add (-11) (-11) (-11) ;;
  .add (-12) (-10) (-10) ;;
  .sub (-12) (-12) (-7) ;;
  .sub (-12) (-12) (-3)

theorem double_run {M : Nat} {m : Mem} (hu : m (-3) = 1) :
    ∃ y, Runs M double m y 5 ∧ Keeps (-10) m y ∧
      y (-10) = m (-10) + m (-10) ∧ y (-11) = m (-11) + m (-11) ∧
      y (-12) = y (-10) + y (-10) - y (-7) - 1 := by
  refine ⟨_, .seq .add (.seq .add (.seq .add (.seq .sub .sub))), ?_, ?_, ?_, ?_⟩
  · repeat' apply Keeps.update (by decide) (by decide)
    exact Keeps.refl _ _
  all_goals simp +decide [put, hu]

theorem twice (x : Int) : x * 2 = x+x := by omega

def inner := Cmd.loop (-12) double

theorem inner_run {B M : Nat} {d : Int} (hM : 100*B+100 ≤ M)
    (l : Nat) {m : Mem} (hj : m (-1) = -1) (hu : m (-3) = 1)
    (hr : m (-7) ≤ B) (hk : 0 < m (-10)) (hle : m (-10) ≤ m (-7))
    (he : m (-10) = m (-11) * d)
    (hg : m (-12) = m (-10) + m (-10) - m (-7) - 1)
    (hl : m (-7) < m (-10) * 2^l) :
    ∃ y, Runs M inner m y (7*l+2) ∧ Keeps (-10) m y ∧
      y (-10) = y (-11) * d ∧ y (-10) ≤ m (-7) ∧ m (-7) < y (-10) + y (-10) := by
  induction l generalizing m with
  | zero => simp at hl; omega
  | succ l ih =>
    have hguard : (m (-12)).natAbs ≤ M := by omega
    by_cases hs : m (-12) < 0
    · obtain ⟨x, run, keep, hxk, hxt, hxg⟩ := double_run (M:=M) hu
      have hxj : x (-1) = -1 := (keep _ (by decide)).trans hj
      have hxu : x (-3) = 1 := (keep _ (by decide)).trans hu
      have hxr : x (-7) = m (-7) := keep _ (by decide)
      have hxe : x (-10) = x (-11) * d := by rw [hxk, hxt, Int.add_mul, ←he]
      have hxl : x (-7) < x (-10) * 2^l := by
        rw [hxr, hxk, Int.add_mul]
        rw [Int.pow_succ, ←Int.mul_assoc, twice] at hl
        exact hl
      obtain ⟨y, next, keep', he', hl', hg'⟩ :=
        ih hxj hxu (by omega) (by omega) (by omega) hxe hxg hxl
      exact ⟨y, (Runs.next hguard hs run hxj next).weaken (by omega),
        keep.trans keep', he', by omega, by omega⟩
    · exact ⟨m, (Runs.stop hguard (by omega) hj).weaken (by omega),
        Keeps.refl _ _, he, hle, by omega⟩

/-- Reset the trial digit to one, corresponding to the divisor in -8. -/
def reset : Cmd :=
  .add (-10) (-8) (-2) ;;
  .one (-11) ;;
  .add (-12) (-10) (-10) ;;
  .sub (-12) (-12) (-7) ;;
  .sub (-12) (-12) (-3)

theorem reset_run {M : Nat} {m : Mem} (hz : m (-2) = 0) (hu : m (-3) = 1) :
    ∃ y, Runs M reset m y 5 ∧ Keeps (-10) m y ∧
      y (-10) = m (-8) ∧ y (-11) = 1 ∧ y (-12) = y (-10) + y (-10) - y (-7) - 1 := by
  refine ⟨_, .seq .add (.seq .one (.seq .add (.seq .sub .sub))), ?_, ?_, ?_, ?_⟩
  · repeat' apply Keeps.update (by decide) (by decide)
    exact Keeps.refl _ _
  all_goals simp +decide [put, hz, hu]

/-- Subtract the maximal fitting digit and update the outer-loop test. -/
def takeDigit : Cmd :=
  .add (-6) (-6) (-11) ;;
  .sub (-7) (-7) (-10) ;;
  .sub (-9) (-8) (-7) ;;
  .sub (-9) (-9) (-3)

theorem take_run {M : Nat} {m : Mem} (hu : m (-3) = 1) :
    ∃ y, Runs M takeDigit m y 4 ∧ Keeps (-6) m y ∧ y (-8) = m (-8) ∧
      y (-6) = m (-6) + m (-11) ∧ y (-7) = m (-7) - m (-10) ∧
      y (-9) = y (-8) - y (-7) - 1 := by
  refine ⟨_, .seq .add (.seq .sub (.seq .sub .sub)), ?_, ?_, ?_, ?_, ?_⟩
  · repeat' apply Keeps.update (by decide) (by decide)
    exact Keeps.refl _ _
  all_goals simp +decide [put, hu]


def outer := Cmd.loop (-9) (reset ;; inner ;; takeDigit)

theorem outer_run {B M L : Nat} {d : Int} (hM : 100*B+100 ≤ M)
    (hd : 0 < d) (hdb : d ≤ B) (hL : (B : Int) < 2^L)
    (n : Nat) {m : Mem} (hj : m (-1) = -1) (hz : m (-2) = 0) (hu : m (-3) = 1)
    (hdv : m (-8) = d) (hr0 : 0 ≤ m (-7)) (hr : m (-7) ≤ B)
    (hg : m (-9) = d - m (-7) - 1) (hl : m (-7) < 2^n) :
    ∃ y, Runs M outer m y ((7*L+13)*n+2) ∧ Keeps (-6) m y ∧ y (-8) = d ∧
      y (-6)*d + y (-7) = m (-6)*d + m (-7) ∧ 0 ≤ y (-7) ∧ y (-7) < d := by
  induction n generalizing m with
  | zero =>
    simp at hl
    exact ⟨m, .stop (by omega) (by omega) hj, Keeps.refl _ _, hdv, rfl, hr0, by omega⟩
  | succ n ih =>
    have hguard : (m (-9)).natAbs ≤ M := by omega
    by_cases hs : m (-9) < 0
    · obtain ⟨x, p, fx, hxk, hxt, hxg⟩ := reset_run (M:=M) hz hu
      have hxj : x (-1) = -1 := (fx _ (by decide)).trans hj
      have hxu : x (-3) = 1 := (fx _ (by decide)).trans hu
      have hxr : x (-7) = m (-7) := fx _ (by decide)
      have hxe : x (-10) = x (-11) * d := by rw [hxk, hdv, hxt, Int.one_mul]
      have hxl : x (-7) < x (-10) * 2^L := by
        have p2 : 0 ≤ (2:Int)^L := by omega
        have t := Int.mul_le_mul_of_nonneg_right (show (1:Int) ≤ x (-10) by omega) p2
        rw [Int.one_mul] at t
        omega
      obtain ⟨a, q, fa, hae, hak, hal⟩ :=
        inner_run hM (d:=d) L hxj hxu (by omega) (by omega) (by omega) hxe hxg hxl
      have f := fx.trans fa
      have hau : a (-3) = 1 := (f _ (by decide)).trans hu
      have har : a (-7) = m (-7) := f _ (by decide)
      have had : a (-8) = d := (f _ (by decide)).trans hdv
      have haq : a (-6) = m (-6) := f _ (by decide)
      obtain ⟨z, s, fz, hzd, hzq, hzr, hzg⟩ := take_run (M:=M) hau
      have fs : Keeps (-6) m z := (f.mono (by decide)).trans fz
      have hzj : z (-1) = -1 := (fs _ (by decide)).trans hj
      have hzz : z (-2) = 0 := (fs _ (by decide)).trans hz
      have hzu : z (-3) = 1 := (fs _ (by decide)).trans hu
      have hzl : z (-7) < 2^n := by
        rw [Int.pow_succ, twice] at hl
        omega
      have hze : z (-6)*d + z (-7) = m (-6)*d + m (-7) := by
        rw [hzq, haq, Int.add_mul, ←hae]
        omega
      obtain ⟨y, r, fy, hy, he, hlo, hhi⟩ :=
        ih hzj hzz hzu (by omega) (by omega) (by omega) (by omega) hzl
      exact ⟨y, (Runs.next hguard hs (p.seq (q.seq s)) hzj r).weaken
        (by rw [Nat.mul_succ]; omega), fs.trans fy, hy, he.trans hze, hlo, hhi⟩
    · exact ⟨m, (Runs.stop hguard (by omega) hj).weaken (by omega),
        Keeps.refl _ _, hdv, rfl, hr0, by omega⟩

end Port.Division
