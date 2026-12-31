/- Modified in December 2026 for Joseph Bebel with OpenAI Codex.
   Carry both logarithmic allowances through the exact final normalization.
   Derived from LamKappa's 3SUM word-RAM port at 58aadcbcb28a (Apache-2.0).
   See NOTICE and licenses/ for attribution and terms. -/
import Submission.Port.RateCore
import Submission.BOne.Closed

/-! B2 on the eleven-position grid.

Adapted from the Apache-2.0 Word RAM 3SUM v2 proof, especially
BOne/SingleProgram.lean and BOne/OuterBounds.lean. We take the original
execution *before* its last rounding to denominator 10000. We now retain
the finer time estimate through the decision theorem.

The two logarithmic allowances pay for distinct operations. One covers
the outer list reduction. The other covers the simulation of the source
machine by the official word RAM. The exponent is reduced only after
both charges have been included. -/
noncomputable section
set_option autoImplicit false
set_option exponentiation.threshold 2100000
set_option maxHeartbeats 730000
set_option maxRecDepth 8400
set_option synthInstance.maxSize 12288

namespace Port.Rate

open Word3 Word3.Ram BOne BOne.Single BOne.Single.Outer

theorem tape_eq {n : Nat} (x : Fin n → Int) :
    sourceLine true n (single x) = tape n x := by
  change compact n (single x) = _
  funext i
  match i with
  | 0 => rfl
  | 1 => rfl
  | j+2 =>
    rw [compact, tape, ←pad_eq]
    by_cases hj : j < n
    · rw [if_pos hj]
      rfl
    rw [if_neg hj, show Instance.pad x j = 0 by unfold Instance.pad; rw [dif_neg hj]]
    have z (k : Nat) : Instance.pad (d:=n) (fun _ => 0) k = 0 := by simp [Instance.pad]
    split <;> exact z _

def work (C n : Nat) := C * Budget.size n ^ (Budget.time+1)

theorem read_cost (n s t : Nat) : t+n+1 ≤ Word3.total n s t := by
  unfold Word3.total inputWords
  omega

theorem fast (κ : Nat) :
    ∃ (c : Code) (d C : Nat), 0 < d ∧ Source κ c d (work C) := by
  obtain ⟨A⟩ := Single.children BOne.Verified.checked (κ+1) 0
  obtain ⟨c,K,u,e,run⟩ := compiled A true
  obtain ⟨d,hd,g⟩ := choose A true K u (machine K c)
  refine ⟨machine K c,d,effort A K e,hd,?_⟩
  intro n x hx
  let X : V (κ+1) 0 := ⟨n,single x,hx,K⟩
  have r := g X rfl
  obtain ⟨start,ready⟩ := BOne.Single.Outer.init A true (x:=X) rfl r
  obtain ⟨y,j,p,b,ok⟩ := run ready
  have t : 16+j+1 ≤ Ram.charge (X.n+X.K) (A.time X.n) e+17 := by
    change j ≤ Ram.charge (X.n+X.K) (A.time X.n) e at b
    omega
  have exec : Run (sourceLine true n (single x)) (2+3*n) (space A X)
      ((n+2)^d) (machine K c) Word3.zero y (16+j+1) := start.seq p
  rw [tape_eq] at exec
  exact ⟨y, space A X, 16+j+1, r.cells, (line_le true n).trans r.line, exec, ok,
    (read_cost n (space A X) (16+j+1)).trans (work_bound A X e t)⟩

theorem allowed (K C : Nat) :
    EndStatement.BigO (clock K (work C)) ((199713609615199637 : Rat) / 109999999999999999) := by
  have priced := absorb Budget.size (Budget.fee 0 2) (2^Budget.unit*4) K C
    (fun n => Budget.allowance n 0 2)
    (fun {n a c u r i} h b =>
      Budget.normalize (n:=n) (a:=a) (c:=c) (u:=u) (r:=r) (i:=i) h b)
  rw [show (399427219230399273 : Nat) = Budget.time + 1 from rfl] at priced
  exact priced

end Port.Rate

theorem Port.solve (h : Port.Bridge) :
    EndStatement.ThreeSum.SolvedInTime ((199713609615199637 : Rat) / 109999999999999999) := by
  apply Port.Rate.transfer h
  intro κ
  obtain ⟨c,d,C,hd,r⟩ := Port.Rate.fast κ
  exact ⟨c,d,Port.Rate.work C,hd,r,fun K => Port.Rate.allowed K C⟩
