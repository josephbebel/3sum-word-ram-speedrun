import Submission.Port.Layout

/-! Scan the first word of every four-word output row. A negative index
in -5 counts up to zero. The sticky flag -4 is either zero or -1.
Neither the loop bound nor an extra tape is supplied by the source proof. -/
namespace Port
namespace Scan

def mark : Cmd := .add (-4) (-1) (-2)

def checkWord : Cmd :=
  .cond (-6) mark
    (.sub (-6) (-2) (-6) ;; .cond (-6) mark .skip)

def fetch : Cmd :=
  .add (-5) (-5) (-3) ;;
  .add (-6) (-5) (-5) ;;
  .add (-6) (-6) (-6) ;;
  .add (-6) (-99) (-6) ;;
  .load (-6) (-6)

def body : Cmd := fetch ;; checkWord

variable {I y : Word3.Ram.Store} {z : Mem} {k M : Nat}

theorem mark_run (l : Layout I y z) :
    Runs M mark z (put z (-4) (-1)) 1 := by
  have p : Runs M mark z (put z (-4) (z (-1) + z (-2))) 1 := .add
  rwa [l.jump, l.zero, Int.add_zero] at p

theorem check_run (l : Layout I y z) (h : (z (-6)).natAbs ≤ M)
    (flag : (z (-4)).natAbs ≤ 1) :
    ∃ v, Runs M checkWord z v 6 ∧ Layout I y v ∧ v (-5) = z (-5) ∧
      (v (-4)).natAbs ≤ 1 ∧ (v (-4) < 0 ↔ z (-4) < 0 ∨ z (-6) ≠ 0) := by
  by_cases s : z (-6) < 0
  · refine ⟨_, (Runs.neg h s (mark_run l)).weaken (by decide), l.temp _, ?_, ?_, ?_⟩
    · simp [put]
    · simp
    · rw [put_same]; omega
  let v := put z (-6) (-(z (-6)))
  have lv : Layout I y v := l.temp _
  have val : v (-6) = -z (-6) := put_same _ _ _
  have hv : (v (-6)).natAbs ≤ M := by rw [val, Int.natAbs_neg]; exact h
  have sub : Runs M (.sub (-6) (-2) (-6)) z v 1 := by
    unfold v
    rw [show -z (-6) = z (-2) - z (-6) by rw [l.zero]; omega]
    exact .sub
  by_cases hn : 0 < z (-6)
  · have run : Runs M (.cond (-6) mark .skip) v (put v (-4) (-1)) 3 :=
      .neg hv (by omega) (mark_run lv)
    refine ⟨_, Runs.nonneg h (by omega) (sub.seq run) (lv.temp _).jump, lv.temp _, ?_, ?_, ?_⟩
    · simp [v,put]
    · simp
    · rw [put_same]; omega
  have run : Runs M (.cond (-6) mark .skip) v v 2 :=
    .nonneg hv (by omega) .skip lv.jump
  refine ⟨v, (Runs.nonneg h (by omega) (sub.seq run) lv.jump).weaken (by decide),
    lv, ?_, ?_, ?_⟩
  · simp [v,put]
  · simpa [v,put] using flag
  · simp [v,put]; omega

theorem fetch_run (l : Layout I y z) (hk : z (-5) = -((k+1 : Nat) : Int))
    (hm : 100+4*k ≤ M) :
    ∃ v, Runs M fetch z v 5 ∧ Layout I y v ∧ v (-5) = -(k : Int) ∧
      v (-6) = y (4*k) ∧ v (-4) = z (-4) := by
  let a := put z (-5) (-(k : Int))
  let b := put a (-6) (-2 * (k : Int))
  let c := put b (-6) (-4 * (k : Int))
  let d := put c (-6) (cell (4*k))
  let e := put d (-6) (y (4*k))
  have la : Layout I y a := l.temp _
  have lb : Layout I y b := la.temp _
  have lc : Layout I y c := lb.temp _
  have ld : Layout I y d := lc.temp _
  have le : Layout I y e := ld.temp _
  have p : Runs M (.add (-5) (-5) (-3)) z a 1 := by
    unfold a
    rw [show -(k : Int) = z (-5) + z (-3) by rw [l.unit]; omega]
    exact .add
  have q : Runs M (.add (-6) (-5) (-5)) a b 1 := by
    unfold b
    rw [show -2 * (k : Int) = a (-5) + a (-5) by simp [a]; omega]
    exact .add
  have r : Runs M (.add (-6) (-6) (-6)) b c 1 := by
    unfold c
    rw [show -4 * (k : Int) = b (-6) + b (-6) by simp [b]; omega]
    exact .add
  have s : Runs M (.add (-6) (-99) (-6)) c d 1 := by
    unfold d
    rw [show cell (4*k) = c (-99) + c (-6) by rw [lc.base]; simp [cell,c]; omega]
    exact .add
  have v : Runs M (.load (-6) (-6)) d e 1 := by
    have addr : d (-6) = cell (4*k) := put_same _ _ _
    have bound : (d (-6)).natAbs ≤ M := by rw [addr]; unfold cell; omega
    unfold e
    rw [← ld.work, ← addr]
    exact .load bound
  exact ⟨e,p.seq (q.seq (r.seq (s.seq v))),le,by simp [e,d,c,b,a,put],
    put_same _ _ _,by simp [e,d,c,b,a,put]⟩

def seen (y : Word3.Ram.Store) (k : Nat) : Prop := ∃ i < k, y (4*i) ≠ 0

theorem seen_succ (y : Word3.Ram.Store) (k : Nat) :
    seen y (k+1) ↔ y (4*k) ≠ 0 ∨ seen y k := by
  constructor
  · rintro ⟨i,hi,ne⟩
    by_cases h : i = k
    · subst i; exact .inl ne
    · exact .inr ⟨i,by omega,ne⟩
  · rintro (h | ⟨i,hi,h⟩)
    · exact ⟨k,Nat.lt_succ_self k,h⟩
    · exact ⟨i,by omega,h⟩

theorem loop_run (l : Layout I y z) (hy : Word3.Ram.Fits M y)
    (hk : z (-5) = -(k : Int)) (hm : 100+4*k ≤ M) (flag : (z (-4)).natAbs ≤ 1) :
    ∃ f, Runs M (.loop (-5) body) z f (13*k+2) ∧
      (f (-4)).natAbs ≤ 1 ∧ (f (-4) < 0 ↔ z (-4) < 0 ∨ seen y k) := by
  induction k generalizing z with
  | zero =>
    refine ⟨z, .stop (by omega) (by omega) l.jump, flag, ?_⟩
    simp [seen]
  | succ k ih =>
    obtain ⟨v,p,lv,vi,vw,vf⟩ := fetch_run (M:=M) l hk (by omega)
    obtain ⟨u,q,lu,ui,uf,test⟩ := check_run lv (M:=M) (by rw [vw]; exact hy _)
      (by rw [vf]; exact flag)
    obtain ⟨f,r,hf,found⟩ := ih lu (ui.trans vi) (by omega) uf
    refine ⟨f, (Runs.next (by omega) (by omega) (p.seq q) lu.jump r).weaken (by omega), hf, ?_⟩
    rw [found, test, vw, vf, seen_succ, or_assoc]

end Scan

def scan : Cmd :=
  .sub (-4) (-2) (-2) ;; .sub (-5) (-2) 0 ;; .loop (-5) Scan.body

theorem scan_run {n B M : Nat} {x : Fin n → Int} {y : Word3.Ram.Store} {z : Mem}
    (l : Layout (tape n x) y z) (hy : Word3.Ram.Fits B y) (hn : 2+3*n ≤ B)
    (hm : 100*B+100 ≤ M) :
    ∃ f, Runs M scan z f (50*(n+1)) ∧ (f (-4)).natAbs ≤ M ∧
      (f (-4) < 0 ↔ ∃ k : Fin n, y (4*k.val) ≠ 0) := by
  let a := put z (-4) 0
  let b := put a (-5) (-(n : Int))
  have la : Layout (tape n x) y a := l.temp _
  have lb : Layout (tape n x) y b := la.temp _
  have p : Runs M (.sub (-4) (-2) (-2)) z a 1 := by
    have p' : Runs M (.sub (-4) (-2) (-2)) z (put z (-4) (z (-2)-z (-2))) 1 := .sub
    simpa [a] using p'
  have q : Runs M (.sub (-5) (-2) 0) a b 1 := by
    have size : a 0 = (n : Int) := la.raw 0
    unfold b
    rw [show -(n : Int) = a (-2) - a 0 by rw [la.zero, size]; omega]
    exact .sub
  have flag : b (-4) = 0 := by simp [a,b,put]
  have fit : Word3.Ram.Fits M y := fun i => Nat.le_trans (hy i) (by omega)
  obtain ⟨f,r,hf,h⟩ := Scan.loop_run (k:=n) lb fit (put_same _ _ _)
    (by omega) (by rw [flag]; decide)
  refine ⟨f,(p.seq (q.seq r)).weaken (by omega),by omega,?_⟩
  rw [h,flag,or_iff_right (Int.lt_irrefl 0)]
  constructor
  · rintro ⟨i,hi,ne⟩
    exact ⟨⟨i,hi⟩,ne⟩
  · rintro ⟨i,ne⟩
    exact ⟨i.val,i.isLt,ne⟩

end Port
