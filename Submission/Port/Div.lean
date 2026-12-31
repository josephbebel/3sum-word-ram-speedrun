import Submission.Port.DivPos

/-! Signed Euclidean division. The argument ports are -4 and -5, the
result ports -6 and -7. Scratch storage uses -8 through -12 only. -/
namespace Port.Division

set_option autoImplicit false
set_option maxHeartbeats 900000

def normalize : Cmd :=
  .cond (-5) (.sub (-8) (-2) (-5)) (.add (-8) (-2) (-5)) ;;
  .sub (-9) (-2) (-8)

theorem normalize_run {M : Nat} {m : Mem}
    (hj : m (-1) = -1) (hz : m (-2) = 0) (hy : (m (-5)).natAbs ≤ M) :
    ∃ y, Runs M normalize m y 4 ∧ Keeps (-8) m y ∧
      y (-8) = ((m (-5)).natAbs : Int) ∧ y (-9) = -y (-8) := by
  by_cases h : m (-5) < 0
  · refine ⟨_, .seq (.neg hy h .sub) .sub, ?_, ?_, ?_⟩
    · repeat' apply Keeps.update (by decide) (by decide)
      exact Keeps.refl _ _
    all_goals simp +decide [put, hz] <;> omega
  · refine ⟨_, .seq (.nonneg hy (by omega) .add (by simp +decide [put, hj])) .sub, ?_, ?_, ?_⟩
    · repeat' apply Keeps.update (by decide) (by decide)
      exact Keeps.refl _ _
    all_goals simp +decide [put, hz] <;> omega

def reduced (x : Int) := if x < 0 then -1-x else x

def start : Cmd :=
  .cond (-4) (.sub (-7) (-1) (-4)) (.add (-7) (-2) (-4)) ;;
  .sub (-6) (-2) (-2) ;;
  .sub (-9) (-8) (-7) ;;
  .sub (-9) (-9) (-3)

theorem start_run {M : Nat} {m : Mem}
    (hj : m (-1) = -1) (hz : m (-2) = 0) (hu : m (-3) = 1) (hx : (m (-4)).natAbs ≤ M) :
    ∃ y, Runs M start m y 6 ∧ Keeps (-6) m y ∧ y (-8) = m (-8) ∧
      y (-6) = 0 ∧ y (-7) = reduced (m (-4)) ∧ y (-9) = y (-8) - y (-7) - 1 := by
  by_cases h : m (-4) < 0
  · refine ⟨_, .seq (.neg hx h .sub) (.seq .sub (.seq .sub .sub)), ?_, ?_, ?_, ?_, ?_⟩
    · repeat' apply Keeps.update (by decide) (by decide)
      exact Keeps.refl _ _
    all_goals simp +decide [put, reduced, h, hj, hz, hu]
  · refine ⟨_, .seq (.nonneg hx (by omega) .add (by simp +decide [put, hj]))
      (.seq .sub (.seq .sub .sub)), ?_, ?_, ?_, ?_, ?_⟩
    · repeat' apply Keeps.update (by decide) (by decide)
      exact Keeps.refl _ _
    all_goals simp +decide [put, reduced, h, hz, hu]

/-- For x negative, x = -1-(q*d+r) = (-1-q)*d+(d-r-1). -/
def restore : Cmd :=
  .cond (-4)
    (.sub (-6) (-1) (-6) ;; .sub (-7) (-8) (-7) ;; .sub (-7) (-7) (-3))
    .skip

theorem restore_run {M : Nat} {m : Mem} {d : Int}
    (hj : m (-1) = -1) (hu : m (-3) = 1) (hx : (m (-4)).natAbs ≤ M)
    (hd : m (-8) = d) (he : m (-6)*d + m (-7) = reduced (m (-4)))
    (hl : 0 ≤ m (-7)) (hh : m (-7) < d) :
    ∃ y, Runs M restore m y 5 ∧ Keeps (-6) m y ∧
      y (-6)*d + y (-7) = m (-4) ∧ 0 ≤ y (-7) ∧ y (-7) < d := by
  by_cases h : m (-4) < 0
  · simp [reduced,h] at he
    refine ⟨_, .neg hx h (.seq .sub (.seq .sub .sub)), ?_, ?_, ?_, ?_⟩
    · repeat' apply Keeps.update (by decide) (by decide)
      exact Keeps.refl _ _
    · simp +decide [put, hj, hu, hd, Int.sub_mul, Int.neg_mul, Int.one_mul]
      omega
    all_goals simp +decide [put, hu, hd]; omega
  · simp [reduced,h] at he
    exact ⟨m, Runs.weaken (.nonneg hx (by omega) .skip hj) (by decide),
      Keeps.refl _ _, he, hl, hh⟩

def sign : Cmd := .cond (-5) (.sub (-6) (-2) (-6)) .skip

theorem sign_run {M : Nat} {m : Mem} {d : Int}
    (hj : m (-1) = -1) (hz : m (-2) = 0) (hy : (m (-5)).natAbs ≤ M)
    (hd : d = ((m (-5)).natAbs : Int)) (he : m (-6)*d + m (-7) = m (-4))
    (hl : 0 ≤ m (-7)) (hh : m (-7) < d) :
    ∃ y, Runs M sign m y 3 ∧ Keeps (-6) m y ∧
      y (-6) = m (-4) / m (-5) ∧ y (-7) = m (-4) % m (-5) := by
  by_cases h : m (-5) < 0
  · have hd' : d = -m (-5) := by omega
    rw [hd', Int.mul_neg, Int.mul_comm] at he
    have eq := (Int.ediv_emod_unique' (a:=m (-4)) (r:=m (-7)) (q:=-m (-6)) h).mpr
      ⟨by rw [Int.mul_neg]; omega, hl, by omega⟩
    refine ⟨_, .neg hy h .sub, Keeps.update (by decide) (by decide) (Keeps.refl _ _), ?_, ?_⟩
    all_goals simp +decide [put, hz, eq.1, eq.2]
  · have hd' : d = m (-5) := by omega
    have eq := (Int.ediv_emod_unique (a:=m (-4)) (b:=m (-5)) (r:=m (-7)) (q:=m (-6))
      (by omega)).mpr ⟨by rw [Int.mul_comm, ←hd']; omega, hl, by omega⟩
    exact ⟨m, Runs.weaken (.nonneg hy (by omega) .skip hj) (by decide),
      Keeps.refl _ _, eq.1.symm, eq.2.symm⟩

end Port.Division

namespace Port
open Division

def divCmd : Cmd :=
  normalize ;;
  .cond (-9) (start ;; outer ;; restore ;; sign)
    (.sub (-6) (-2) (-2) ;; .sub (-7) (-2) (-2))

private theorem divPrice (l : Nat) :
    4 + (6 + ((7*(l+1)+13)*(l+1)+2 + (5+3)) + 2) ≤ 1000*(l+2)^2 := by
  simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_add, Nat.add_mul, Nat.mul_one,
    Nat.mul_assoc]
  omega

theorem divRun {m : Mem} {B M : Nat} (hp : 1 ≤ B) (hM : 100*B+100 ≤ M)
    (hj : m (-1) = -1) (hz : m (-2) = 0) (hu : m (-3) = 1)
    (hx : (m (-4)).natAbs ≤ B) (hy : (m (-5)).natAbs ≤ B) :
    ∃ y, Runs M divCmd m y (1000*(B.log2+2)^2) ∧
      y (-6) = (if m (-5) = 0 then 0 else m (-4) / m (-5)) ∧
      y (-7) = (if m (-5) = 0 then 0 else m (-4) % m (-5)) ∧
      ∀ i, i ≤ -99 ∨ -3 ≤ i → y i = m i := by
  obtain ⟨a, pa, fa, had, hag⟩ := normalize_run (M:=M) hj hz (by omega)
  have haj : a (-1) = -1 := (fa _ (by decide)).trans hj
  have haz : a (-2) = 0 := (fa _ (by decide)).trans hz
  have hau : a (-3) = 1 := (fa _ (by decide)).trans hu
  have hax : a (-4) = m (-4) := fa _ (by decide)
  have guard : (a (-9)).natAbs ≤ M := by omega
  have price := divPrice B.log2
  by_cases h : m (-5) = 0
  · have zero : ∃ y, Runs M (.sub (-6) (-2) (-2) ;; .sub (-7) (-2) (-2)) a y 2 ∧
        Keeps (-6) a y ∧ y (-6) = 0 ∧ y (-7) = 0 := by
      refine ⟨_, .seq .sub .sub, ?_, ?_, ?_⟩
      · repeat' apply Keeps.update (by decide) (by decide)
        exact Keeps.refl _ _
      all_goals simp +decide [put]
    obtain ⟨y, py, fy, hyq, hyr⟩ := zero
    have hyj : y (-1) = -1 := (fy _ (by decide)).trans haj
    have f := (fa.mono (show (-8:Int) ≤ -6 by decide)).trans fy
    exact ⟨y, Runs.weaken (pa.seq (.nonneg guard (by omega) py hyj)) (by omega),
      by simpa [h] using hyq, by simpa [h] using hyr, fun i hi => f i (by omega)⟩
  let L := B.log2 + 1
  let d : Int := a (-8)
  have hd : 0 < d := by unfold d; omega
  have hdb : d ≤ B := by unfold d; omega
  have hL : (B:Int) < 2^L := by
    have n : B < 2^L := (Nat.log2_lt (by omega : B ≠ 0)).mp (Nat.lt_succ_self _)
    have z : (B:Int) < ((2^L : Nat) : Int) := by omega
    rw [Int.natCast_pow] at z
    exact z
  obtain ⟨b, pb, fb, hbd, hbq, hbr, hbg⟩ := start_run (M:=M) haj haz hau (by omega)
  have hb : 0 ≤ b (-7) ∧ b (-7) ≤ B := by
    rw [hbr, hax, reduced]
    split <;> omega
  have hbj : b (-1) = -1 := (fb _ (by decide)).trans haj
  have hbz : b (-2) = 0 := (fb _ (by decide)).trans haz
  have hbu : b (-3) = 1 := (fb _ (by decide)).trans hau
  obtain ⟨c, pc, fc, hcd, hce, hcl, hch⟩ := outer_run hM hd hdb hL L hbj hbz hbu hbd
    hb.1 hb.2 (by rw [hbg,hbd]) (by omega)
  have f := (((fa.mono (show (-8:Int) ≤ -6 by decide)).trans fb).trans fc)
  have hcj : c (-1) = -1 := (f _ (by decide)).trans hj
  have hcu : c (-3) = 1 := (f _ (by decide)).trans hu
  have hcx : c (-4) = m (-4) := f _ (by decide)
  rw [hbq, Int.zero_mul, Int.zero_add, hbr, hax, ←hcx] at hce
  obtain ⟨u, pu, fu, hue, hul, huh⟩ := restore_run (M:=M) hcj hcu (by omega) hcd hce hcl hch
  have g := f.trans fu
  have huj : u (-1) = -1 := (g _ (by decide)).trans hj
  have huz : u (-2) = 0 := (g _ (by decide)).trans hz
  have hux : u (-4) = m (-4) := g _ (by decide)
  have huy : u (-5) = m (-5) := g _ (by decide)
  rw [hcx, ←hux] at hue
  obtain ⟨y, py, fy, hyq, hyr⟩ := sign_run (M:=M) huj huz (by omega)
    (by rw [huy]; exact had) hue hul huh
  refine ⟨y, Runs.weaken (pa.seq (.neg guard (by omega) (pb.seq (pc.seq (pu.seq py))))) price,
          ?_, ?_, fun i hi => (g.trans fy) i (by omega)⟩
  · rw [hyq, hux, huy, if_neg h]
  · rw [hyr, hux, huy, if_neg h]

end Port
