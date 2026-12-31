import Std
/-! Integer specification of the structured fragment. Only indirect addressing and
signed branches inspect a word. Straight-line arithmetic refines modulo 2^W.
Cell -1 carries the unconditional branch signal. -/
namespace Port

abbrev Mem := Int → Int
def put (m : Mem) (i v : Int) : Mem := fun j => if j = i then v else m j
@[simp] theorem put_same (m : Mem) (i v : Int) : put m i v i = v := by simp [put]
theorem put_ne (m : Mem) {i j : Int} (v : Int) (h : j ≠ i) : put m i v j = m j := by simp [put,h]

inductive Cmd where
  | one (i : Int)
  | add (i j k : Int)
  | sub (i j k : Int)
  | mul (i j k : Int)
  | load (i j : Int)
  | store (i j : Int)
  | skip
  | seq (a b : Cmd)
  | cond (i : Int) (neg nonneg : Cmd)
  | loop (i : Int) (body : Cmd)

infixr:62 " ;; " => Cmd.seq

inductive Runs (M : Nat) : Cmd → Mem → Mem → Nat → Prop where
  | one {m : Mem} {i} : Runs M (.one i) m (put m i 1) 1
  | add {m : Mem} {i j k} : Runs M (.add i j k) m (put m i (m j + m k)) 1
  | sub {m : Mem} {i j k} : Runs M (.sub i j k) m (put m i (m j - m k)) 1
  | mul {m : Mem} {i j k} : Runs M (.mul i j k) m (put m i (m j * m k)) 1
  | load {m : Mem} {i j} (h : (m j).natAbs ≤ M) :
      Runs M (.load i j) m (put m i (m (m j))) 1
  | store {m : Mem} {i j} (h : (m i).natAbs ≤ M) :
      Runs M (.store i j) m (put m (m i) (m j)) 1
  | skip {m} : Runs M .skip m m 0
  | seq {a b m x y t u} (p : Runs M a m x t) (q : Runs M b x y u) :
      Runs M (.seq a b) m y (t+u)
  | neg {i a b} {m x : Mem} {t} (h : (m i).natAbs ≤ M) (s : m i < 0)
      (p : Runs M a m x t) : Runs M (.cond i a b) m x (t+2)
  | nonneg {i a b} {m x : Mem} {t} (h : (m i).natAbs ≤ M) (s : 0 ≤ m i)
      (p : Runs M b m x t) (j : x (-1) = -1) : Runs M (.cond i a b) m x (t+2)
  | stop {i a} {m : Mem} (h : (m i).natAbs ≤ M) (s : 0 ≤ m i) (j : m (-1) = -1) :
      Runs M (.loop i a) m m 2
  | next {i a} {m x y : Mem} {t u} (h : (m i).natAbs ≤ M) (s : m i < 0)
      (p : Runs M a m x t) (j : x (-1) = -1) (q : Runs M (.loop i a) x y u) :
      Runs M (.loop i a) m y (t+u+2)
  | weaken {a m x t u} (p : Runs M a m x t) (h : t ≤ u) : Runs M a m x u

end Port
