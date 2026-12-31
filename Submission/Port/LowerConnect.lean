import Submission.Port.Lower
import Submission.Port.LowerBounds
import Submission.Port.Scan

/-! Charge initialization, the core simulation, the complete output scan,
and the final test and halt in the same official execution. -/
namespace Port

theorem run_program {n d W T u : Nat} {x : Fin n → Int}
    {y : Word3.Ram.Store} {core : Cmd}
    (hy : Word3.Ram.Fits ((n+2)^d) y)
    (hn : 2+3*n ≤ (n+2)^d) (hw : (2*d+10)*(n.log2+1) ≤ W)
    (ht : 105+(u+50*(n+1))+2 ≤ T)
    (run : ∀ z, Layout (tape n x) (fun _ => 0) z →
      ∃ z', Runs (100*(n+2)^d+100) core z z' u ∧ Layout (tape n x) y z') :
    ∃ v out, EndStatement.exec (program (init ;; core ;; scan)) T 0
      (EndStatement.loadWords W ((n : Int) :: List.ofFn x)) = some (v, out) ∧
      (v = true ↔ ∃ k : Fin n, y (4*k.val) ≠ 0) := by
  let M := 100*(n+2)^d+100
  obtain ⟨z,p,l⟩ := start n M x
  obtain ⟨a,q,la⟩ := run z l
  obtain ⟨f,r,hf,h⟩ := scan_run la hy hn (Nat.le_refl M)
  have hW : 1 ≤ W := by rw [Nat.mul_succ] at hw; omega
  have load : EndStatement.loadWords W ((n : Int) :: List.ofFn x) =
      fun i => BitVec.ofInt W (rawMem n x i) := by
    funext i
    simp only [EndStatement.loadWords,rawMem]
    split <;> simp
  obtain ⟨out,e⟩ := execute (p.seq (q.seq r)) (by unfold M;omega) (width_bound hw) hW hf ht
  rw [load]
  exact ⟨_, out,e, by simpa using h⟩

end Port
