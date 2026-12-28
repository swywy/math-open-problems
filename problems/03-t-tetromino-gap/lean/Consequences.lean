import Rules

namespace Strip

theorem unique {h n g g' : Nat} (a : Exact h n g) (b : Exact h n g') : g=g' := by
  obtain ⟨P,HP,x⟩ := a.1
  obtain ⟨Q,HQ,y⟩ := b.1
  have := b.2 P HP
  have := a.2 Q HQ
  omega

def Eventually (s : Rule) (p : Nat) : Prop :=
  ∃ b, ∀ n, b≤n → s.err (n+p)=s.err n

def Sharp (s : Rule) (lower bound first : Nat) : Prop :=
  (∀ n, lower≤n → s.err n ≤ bound) ∧
  lower≤first ∧ s.err first=bound ∧
  (∀ n, lower≤n → n<first → s.err n<bound)

def Least (s : Rule) : Prop :=
  (∀ n, s.k≤n → s.err (n+s.p)=s.err n) ∧
  (∀ b, (∀ n, b≤n → s.err (n+s.p)=s.err n) → s.k≤b) ∧
  ∀ d, 0<d → Eventually s d → s.p≤d

def finiteSharp (s : Rule) (lo b f : Nat) : Bool :=
  decide (lo≤f) && (s.err f==b) &&
  (List.range f).all (fun i => decide (i<lo ∨ s.err i<b)) &&
  (List.range s.k).all (fun i => decide (i<lo ∨ s.err i≤b)) &&
  s.cycle.all (fun v => decide (v≤b))

def finiteLeast (s : Rule) : Bool :=
  (s.err (s.k-1+s.p) != s.err (s.k-1)) &&
  (List.range s.p).all (fun d => d==0 ||
    (List.range s.p).any (fun j => s.err (s.k+j+d) != s.err (s.k+j)))

variable {s : Rule} {lo b f : Nat}

theorem sharp_ok (v : finiteSharp s lo b f=true) : Sharp s lo b f := by
  simp only [finiteSharp,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,
    List.all_eq_true,List.mem_range] at v
  refine ⟨?_,v.1.1.1.1,v.1.1.1.2,?_⟩
  · intro n hn
    by_cases x : n<s.k
    · exact (v.1.2 n x).resolve_left (by omega)
    rw [Rule.err,if_neg x]
    cases e : s.cycle[n%s.p]? with
    | none => exact Nat.zero_le _
    | some y =>
      have ym : y ∈ s.cycle := List.mem_of_getElem? e
      exact v.2 _ ym
  · intro n hn u
    exact (v.1.1.2 n u).resolve_left (by omega)

theorem shift_many {n : Nat} (e : s.k ≤ n) (m : Nat) :
    s.err (n + m*s.p) = s.err n := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul,← Nat.add_assoc,Rule.err_period (by omega),ih]

theorem least_ok (hs : s.Valid) (v : finiteLeast s=true) : Least s := by
  simp only [finiteLeast,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne,
    List.all_eq_true,List.any_eq_true,List.mem_range] at v
  refine ⟨fun _ x => Rule.err_period x,?_,?_⟩
  · intro l e
    exact Nat.le_of_not_gt (fun lt => v.1 (e _ (by omega)))
  · rintro d hd ⟨l,e⟩
    apply Nat.le_of_not_gt
    intro dp
    obtain ⟨j,_,ne⟩ := (v.2 d dp).resolve_left (by omega)
    have lp : l ≤ l*s.p := Nat.le_mul_of_pos_right l hs.period
    have a := e (s.k+j+l*s.p) (by omega)
    rw [show s.k+j+l*s.p+d=s.k+j+d+l*s.p by omega,
      shift_many (show s.k≤s.k+j+d by omega),shift_many (show s.k≤s.k+j by omega)] at a
    exact ne a

/-- The compact formula stores its short corrections as repeated entries
    worth four cells each. Modulo is always the nonnegative remainder. -/
structure Short where
  c : Nat
  plus : List Nat
  minus : List Nat

def ordinary (s : Rule) (c r : Nat) : Nat :=
  (r+4*(c+((s.a*r+(s.p-c))%s.p)))/s.p

def compact (s : Rule) (a : Short) (n : Nat) : Nat :=
  if n=0 then 0 else
  let val := ordinary s a.c (n%s.p)
  if n<s.k then val+4*a.plus.count n-4*a.minus.count n else val

def finiteShort (s : Rule) (a : Short) : Bool :=
  (List.range s.k).all (fun n => s.err n == compact s a n) &&
  (List.range s.p).all (fun r => s.cycle[r]?.getD 0 == ordinary s a.c r)

theorem compact_ok {a : Short} (V : s.Valid) (K : 0<s.k) (e : finiteShort s a=true)
    (n : Nat) : s.err n = compact s a n := by
  simp only [finiteShort,Bool.and_eq_true,List.all_eq_true,List.mem_range,beq_iff_eq] at e
  by_cases z : n<s.k
  · exact e.1 n z
  simp only [compact,Rule.err,if_neg z,if_neg (show n≠0 by omega)]
  exact e.2 _ (Nat.mod_lt _ V.period)

def short5 : Short := ⟨0,[1,5,15],[]⟩
def short7 : Short := ⟨0,[1,3,7,10],[]⟩
def short9 : Short := ⟨6,[1,19,23,27],[18]⟩
def short11 : Short := ⟨20,[1,1],[2,6,22]⟩

theorem best5 : Sharp wide5 16 4 19 := sharp_ok (by decide +kernel)
theorem best7 : Sharp wide7 11 4 11 := sharp_ok (by decide +kernel)
theorem best9 : Sharp wide9 2 6 14 := sharp_ok (by decide +kernel)
theorem best11 : Sharp wide11 2 7 29 := sharp_ok (by decide +kernel)

theorem least5 : Least wide5 := least_ok v5 (by decide +kernel)
theorem least7 : Least wide7 := least_ok v7 (by decide +kernel)
theorem least9 : Least wide9 := least_ok v9 (by decide +kernel)
theorem least11 : Least wide11 := least_ok v11 (by decide +kernel)

theorem formula5 : ∀ n, wide5.err n=compact wide5 short5 n :=
  compact_ok v5 (by decide) (by decide +kernel)
theorem formula7 : ∀ n, wide7.err n=compact wide7 short7 n :=
  compact_ok v7 (by decide) (by decide +kernel)
theorem formula9 : ∀ n, wide9.err n=compact wide9 short9 n :=
  compact_ok v9 (by decide) (by decide +kernel)
theorem formula11 : ∀ n, wide11.err n=compact wide11 short11 n :=
  compact_ok v11 (by decide) (by decide +kernel)

end Strip
