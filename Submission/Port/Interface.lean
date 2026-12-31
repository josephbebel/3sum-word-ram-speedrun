import Submission.Word3.Machine
import Submission.EndStatement

/-! The virtual tape, the execution obligation, and its uniform time factor.
The width and time coefficients must precede the input, the source trace
and the actual machine word width. -/
set_option autoImplicit false
namespace Port

def tape (n : Nat) (x : Fin n → Int) : Word3.Ram.Store
  | 0 => n
  | 1 => n
  | i+2 => (List.ofFn x).getD i 0

def Bridge : Prop :=
  ∀ (c : Word3.Ram.Code) (d : Nat), 0 < d →
    ∃ (P : List EndStatement.Instr) (b K : Nat),
      ∀ (n : Nat) (x : Fin n → Int) (s t : Nat) (y : Word3.Ram.Store),
        s ≤ (n+2)^d → 2+3*n ≤ (n+2)^d →
        Word3.Ram.Run (tape n x) (2+3*n) s ((n+2)^d) c (fun _ => 0) y t →
        ∀ W ≥ b*(n.log2+1), ∀ T ≥ K*(t+n+1)*((n+2).log2+2)^2,
          ∃ v out, EndStatement.exec P T 0
            (EndStatement.loadWords W ((n : Int) :: List.ofFn x)) = some (v, out) ∧
            (v = true ↔ ∃ k : Fin n, y (4*k.val) ≠ 0)

end Port
