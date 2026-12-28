import Rules

namespace Strip.Rule

def block (s : Rule) (n : Nat) (L : Log) : Nat → Log
  | 0 => L
  | k+1 => s.next (n+k) (s.block n L k)

theorem through (s : Rule) (n k : Nat) (L M : Log) (a : s.stream n=L)
    (b : s.block n L k=M) : s.stream (n+k)=M := by
  rw [← b]
  clear b
  induction k with
  | zero => exact a
  | succ k ih => rw [← Nat.add_assoc n k 1,stream,block,ih]
end Strip.Rule
