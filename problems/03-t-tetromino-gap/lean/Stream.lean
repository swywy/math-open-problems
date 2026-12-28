import Invariant

/-! An arithmetic schedule keeps the live scores small. A successful finite
   run gives both a matching packing and the upper bound on every packing.
   Equality of logs after one period implies an infinite tail by induction. -/
namespace Strip

structure Rule where
  h : Nat
  p : Nat
  k : Nat
  init : List Nat
  cycle : List Nat
  deriving Repr

namespace Rule

def a (s : Rule) := (s.h*s.p-1)/4

def err (s : Rule) (n : Nat) : Nat :=
  if n<s.k then s.init[n]?.getD 0 else s.cycle[n%s.p]?.getD 0

def gap (s : Rule) (n : Nat) : Nat := n/s.p+s.err n
def base (s : Rule) (t : Nat) : Nat := t*s.a/(s.h*s.p)

structure Valid (s : Rule) : Prop where
  wide : 3 ≤ s.h
  period : 0 < s.p
  area : s.h*s.p=4*s.a+1

variable {s : Rule} {t n : Nat}

theorem size_pos (v : s.Valid) : 0<s.h*s.p := by have := v.area;omega

theorem base_period (v : s.Valid) (t : Nat) :
    s.base (t+s.h*s.p) = s.base t + s.a := by
  unfold base;rw [Nat.add_mul,Nat.add_mul_div_left _ _ (size_pos v)]

theorem base_step (v : s.Valid) (t : Nat) :
    s.base (t+1)=s.base t ∨ s.base (t+1)=s.base t+1 := by
  have z := size_pos v
  have e : s.a ≤ s.h*s.p := by have := v.area;omega
  have l := Nat.div_le_div_right (c:=s.h*s.p) (Nat.le_add_right (t*s.a) s.a)
  have u := Nat.div_le_div_right (c:=s.h*s.p) (Nat.add_le_add_left e (t*s.a))
  have d := Nat.add_mul_div_left (t*s.a) 1 z
  rw [Nat.mul_one] at d
  unfold base;rw [Nat.succ_mul];omega

theorem err_period (e : s.k≤n) : s.err (n+s.p)=s.err n := by
  unfold err;rw [if_neg (by omega),if_neg (by omega),Nat.add_mod_right]

theorem gap_period (v : s.Valid) (e : s.k≤n) : s.gap (n+s.p)=s.gap n+1 := by
  have d := Nat.add_mul_div_left n 1 v.period
  rw [Nat.mul_one] at d
  unfold gap;rw [err_period e,d];omega

structure Log where
  board : Board
  ok : Bool
  deriving DecidableEq, Repr

def tick (s : Rule) (t : Nat) (L : Log) : Log :=
  let A := raw s.h (t%s.h) L.board
  let k := L.ok && bounded s.h L.board
  if s.base (t+1) = s.base t then ⟨A,k⟩ else ⟨lower s.h A,k && safe s.h A⟩

def steps (s : Rule) (t : Nat) (L : Log) : Nat → Log
  | 0 => L
  | i+1 => s.tick (t+i) (steps s t L i)

def need (s : Rule) (n : Nat) :=
  (s.h*n+8 - (s.gap n+4*s.base (s.h*n)))/4

def judge (s : Rule) (n : Nat) (A : Board) : Bool :=
  let q := s.need n
  (4*(s.base (s.h*n)+q)+s.gap n == s.h*n+8) && reads s.h A q

def next (s : Rule) (n : Nat) (L : Log) : Log :=
  let F := s.steps (s.h*n) L s.h
  ⟨F.board, F.ok && s.judge (n+1) F.board⟩

def stream (s : Rule) : Nat → Log
  | 0 => ⟨start s.h,s.judge 0 (start s.h)⟩
  | n+1 => s.next n (stream s n)

theorem tick_valid (v : s.Valid) {L : Log} (e : (s.tick t L).ok = true) :
    L.ok = true ∧
    (Inv s.h t (s.base t) L.board →
       Inv s.h (t+1) (s.base (t+1)) (s.tick t L).board) := by
  unfold tick at *
  dsimp only at *
  split at e <;> rename_i h
  · rw [if_pos h]
    simp only [Bool.and_eq_true] at e
    rw [h]
    exact ⟨e.1,raw_inv v.wide (small_ok e.2)⟩
  · rw [if_neg h]
    simp only [Bool.and_eq_true] at e
    rw [(base_step v t).resolve_left h]
    exact ⟨e.1.1,fun I => inv_lower v.wide e.2 (raw_inv v.wide (small_ok e.1.2) I)⟩

theorem steps_valid (v : s.Valid) {L : Log} {m : Nat} (e : (s.steps t L m).ok = true) :
    L.ok=true ∧ (Inv s.h t (s.base t) L.board →
      Inv s.h (t+m) (s.base (t+m)) (s.steps t L m).board) := by
  induction m with
  | zero => exact ⟨e,id⟩
  | succ m ih =>
    rw [steps] at e
    obtain ⟨f,g⟩ := tick_valid v e
    obtain ⟨p,q⟩ := ih f
    exact ⟨p,fun h => g (q h)⟩

theorem next_valid (v : s.Valid) {L : Log} (e : (s.next n L).ok=true) :
    L.ok=true ∧ (Inv s.h (s.h*n) (s.base (s.h*n)) L.board →
      Inv s.h (s.h*(n+1)) (s.base (s.h*(n+1))) (s.next n L).board) := by
  simp only [next,Bool.and_eq_true] at e
  rw [Nat.mul_succ]
  exact steps_valid v e.1

theorem stream_inv (v : s.Valid) (e : (s.stream n).ok=true) :
    Inv s.h (s.h*n) (s.base (s.h*n)) (s.stream n).board := by
  induction n with
  | zero =>
    rw [stream,Nat.mul_zero];simp only [base,Nat.zero_mul,Nat.zero_div]
    exact inv_start s.h
  | succ n ih =>
    rw [stream] at e ⊢
    obtain ⟨f,j⟩ := next_valid v e
    exact j (ih f)

theorem stream_exact (v : s.Valid) (e : (s.stream n).ok=true) :
    Exact s.h n (s.gap n) := by
  have I := stream_inv v e
  have e' : s.judge n (s.stream n).board = true := by
    cases n with
    | zero => exact e
    | succ m =>
      rw [stream] at e ⊢
      exact (Bool.and_eq_true _ _ |>.mp e).2
  simp only [judge,Bool.and_eq_true,beq_iff_eq] at e'
  exact inv_exact v.wide I e'.2 e'.1

theorem tick_period (v : s.Valid) (t : Nat) (L : Log) :
    s.tick (t+s.h*s.p) L=s.tick t L := by
  unfold tick
  rw [Nat.add_mul_mod_self_left,show t+s.h*s.p+1=t+1+s.h*s.p by omega,
    base_period v,base_period v]
  simp only [Nat.add_left_inj]

theorem steps_period (v : s.Valid) (t : Nat) (L : Log) (m : Nat) :
    s.steps (t+s.h*s.p) L m=s.steps t L m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [steps,steps,ih,show t+s.h*s.p+m=t+m+s.h*s.p by omega,tick_period v]

theorem judge_period (v : s.Valid) (e : s.k≤n) (A : Board) :
    s.judge (n+s.p) A=s.judge n A := by
  have area := v.area
  have ne : s.need (n+s.p)=s.need n := by
    unfold need
    rw [Nat.mul_add, gap_period v e, base_period v]
    omega
  unfold judge
  rw [ne,Nat.mul_add,gap_period v e,base_period v]
  have eq : (4*(s.base (s.h*n)+s.a+s.need n)+(s.gap n+1) == s.h*n+s.h*s.p+8) =
    (4*(s.base (s.h*n)+s.need n)+s.gap n == s.h*n+8) := by
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq,beq_iff_eq];omega
  exact congrArg (fun b => b && reads s.h A (s.need n)) eq

theorem next_period (v : s.Valid) (e : s.k≤n) (L : Log) :
    s.next (n+s.p) L = s.next n L := by
  simp only [next]
  rw [Nat.mul_add, steps_period v,show n+s.p+1=n+1+s.p by omega,
    judge_period v (by omega : s.k ≤ n + 1)]

theorem stream_period (v : s.Valid) {l : Nat} (kl : s.k≤l)
    (q : s.stream (l+s.p)=s.stream l) (hn : l≤n) :
    s.stream (n+s.p) = s.stream n := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction j with
  | zero => exact q
  | succ m ih =>
    rw [← Nat.add_assoc l m 1, show l+m+1+s.p=l+m+s.p+1 by omega,
      stream,stream,ih,next_period v (by omega)]

theorem ok_earlier (v : s.Valid) {k : Nat} (e : (s.stream k).ok=true)
    (le : n≤k) : (s.stream n).ok=true := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le le
  clear le
  induction j with
  | zero => exact e
  | succ m ih =>
    rw [← Nat.add_assoc n m 1,stream] at e
    exact ih (next_valid v e).1

theorem certify (v : s.Valid) {l : Nat} (kl : s.k≤l)
    (q : s.stream (l+s.p)=s.stream l) (ok : (s.stream (l+s.p)).ok=true) :
    ∀ n, Exact s.h n (s.gap n) := by
  have all : ∀ n, (s.stream n).ok=true := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      by_cases e : m≤l+s.p
      · exact ok_earlier v ok e
      · have z := v.period
        have f := stream_period v kl q (show l≤m-s.p by omega)
        rw [Nat.sub_add_cancel (by omega : s.p ≤ m)] at f
        rw [f]
        exact ih _ (by omega)
  exact fun m => stream_exact v (all m)

end Rule
end Strip
