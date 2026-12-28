import Exact

/-! A relation at a single starting length propagates through the exact
table. All vectors include unreachable entries. The coefficient in the
head of L acts on the *last* sample (highest forward shift). -/
namespace Grid.Exact

def linear : List Int → (Nat → Int) → Int
  | [], _ => 0
  | a :: l, f => a * f l.length + linear l f

theorem linear_congr {f g : Nat → Int} (l : List Int)
    (h : ∀ i, i < l.length → f i = g i) :
    linear l f = linear l g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.length_cons] at h
    rw [linear, linear, h _ (Nat.lt_succ_self _), ih (fun i hi => h i (by omega))]

theorem linear_zero (l : List Int) : linear l (fun _ => 0) = 0 := by
  induction l <;> simp_all [linear]

theorem linear_add (l : List Int) (f g : Nat → Int) :
    linear l (fun i => f i + g i) = linear l f + linear l g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [linear,linear,linear,ih,Int.mul_add]
    omega

theorem linear_scale (l : List Int) (a : Int) (f : Nat → Int) :
    linear l (fun i => a * f i) = a * linear l f := by
  induction l with
  | nil => simp [linear]
  | cons b l ih =>
    rw [linear,linear,ih,Int.mul_add,Int.mul_left_comm b a]

def price (x : Score) := x.map Prod.fst

def eligible : Option Nat → Option Nat → Bool
  | none, _ => false
  | some _, none => true
  | some a, some b => decide (a ≤ b)

theorem elig_pay (k : Nat) (x y : Score) :
    eligible (price (pay k x)) (price (pay k y)) = eligible (price x) (price y) := by
  rcases x with _ | ⟨a,b⟩ <;> rcases y with _ | ⟨c,d⟩ <;>
    simp [pay,price,eligible]

theorem ways_merge (x y : Score) :
    (ways (merge x y) : Int) =
      (if eligible (price x) (price y) then (ways x : Int) else 0) +
      (if eligible (price y) (price x) then (ways y : Int) else 0) := by
  rcases x with _ | ⟨a,b⟩ <;> rcases y with _ | ⟨c,d⟩ <;>
    simp [merge,price,eligible,ways]
  rcases Nat.lt_trichotomy a c with h | rfl | h
  · simp [h, Nat.le_of_lt h, Nat.not_le.mpr h, Nat.not_lt.mpr (Nat.le_of_lt h), ways]
  · simp [ways]
  · simp [h, Nat.le_of_lt h, Nat.not_le.mpr h, Nat.not_lt.mpr (Nat.le_of_lt h), ways]

theorem price_merge (x y : Score) :
    price (merge x y) = if eligible (price x) (price y) then price x else price y := by
  rcases x with _ | ⟨a,b⟩ <;> rcases y with _ | ⟨c,d⟩ <;>
    simp [merge,price,eligible]
  rcases Nat.lt_trichotomy a c with h | rfl | h
  · simp [h, Nat.le_of_lt h, Nat.not_le.mpr h, Nat.not_lt.mpr (Nat.le_of_lt h), ways]
  · simp [ways]
  · simp [h, Nat.le_of_lt h, Nat.not_le.mpr h, Nat.not_lt.mpr (Nat.le_of_lt h), ways]

theorem price_pay (k : Nat) (x : Score) :
    price (pay k x) = (price x).map (k+·) := by
  rcases x with _ | ⟨a,b⟩ <;> rfl

theorem ways_pay (k : Nat) (x : Score) : ways (pay k x) = ways x := by
  rcases x with _ | ⟨a,b⟩ <;> rfl

def Relation (l : List Int) (q : Nat) (f : Nat → Score) : Prop :=
  (∀ i, i < l.length → price (f i) = price (pay (q*i) (f 0))) ∧
  linear l (fun i => (ways (f i) : Int)) = 0

variable {l : List Int} {q : Nat} {f g : Nat → Score}

theorem Relation.pay' (k : Nat) (h : Relation l q f) :
    Relation l q (fun i => pay k (f i)) := by
  constructor
  · intro i hi
    rw [pay_comm (q*i), price_pay k, price_pay k, h.1 i hi]
  · simpa only [ways_pay] using h.2

theorem Relation.pick (h : Relation l q f) (b : Bool) :
    linear l (fun i => if b then (ways (f i) : Int) else 0) = 0 := by
  cases b
  · exact linear_zero _
  · exact h.2

theorem Relation.merge' (a : Relation l q f) (b : Relation l q g) :
    Relation l q (fun i => merge (f i) (g i)) := by
  constructor
  · intro i hi
    rw [price_merge, price_pay, price_merge, a.1 i hi, b.1 i hi, elig_pay]
    split <;> exact price_pay _ _
  · let F (i : Nat) := if eligible (price (f 0)) (price (g 0)) then (ways (f i) : Int) else 0
    let G (i : Nat) := if eligible (price (g 0)) (price (f 0)) then (ways (g i) : Int) else 0
    refine Eq.trans (linear_congr (g := fun i => F i + G i) _ ?_) ?_
    · intro i hi
      rw [ways_merge, a.1 i hi, b.1 i hi, elig_pay, elig_pay]
    · rw [linear_add,show linear l F = 0 from a.pick _,show linear l G = 0 from b.pick _]
      rfl

theorem relation_collect {α : Type} (ss : List α) (F : Nat → α → Score)
    (h : ∀ s, Relation l q (fun i => F i s)) :
    Relation l q (fun i => collect ss (F i)) := by
  induction ss with
  | nil => exact ⟨fun _ _ => rfl, linear_zero _⟩
  | cons s t ih => exact (h s).merge' ih

def VectorLaw (m p q b : Nat) (l : List Int) :=
  ∀ s : State m, Relation l q (fun i => entry (T m (b+p*i)) s)

theorem transfer {m p b : Nat} (h : VectorLaw m p q b l) :
    VectorLaw m p q (b+1) l := by
  intro t
  have e (i : Nat) : entry (T m (b+1+p*i)) t =
      pay (pop t.1) (collect (entry (arcs m) t) (entry (T m (b+p*i)))) := by
    rw [show b+1+p*i = b+p*i+1 by omega]
    change entry (advance (arcs m) (T m (b+p*i))) t = _
    rw [advance,entry_tabulate]
  simp only [e]
  exact (relation_collect (entry (arcs m) t) (fun i => entry (T m (b+p*i))) h).pay' _

theorem count_law {m p b : Nat} (h : VectorLaw m p q b l)
    (n : Nat) (hn : b ≤ n) : linear l (fun i => (zeta m (n+p*i) : Int)) = 0 := by
  have a : VectorLaw m p q n l := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
    clear hn
    induction j with
    | zero => exact h
    | succ j ih => exact transfer ih
  exact (relation_collect (finals m) (fun i => entry (T m (n+p*i))) a).2

#print axioms count_law

end Grid.Exact
