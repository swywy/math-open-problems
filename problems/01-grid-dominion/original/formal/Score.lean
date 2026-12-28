import Grid

/-! A reachable entry records its minimum weight and multiplicity capped at 14.
Unreachable entries use none. All operations use unbounded natural numbers. -/

namespace Grid

def cap : Nat := 14
abbrev Score := Option (Nat × Nat)

def merge : Score → Score → Score
  | none, y => y
  | x, none => x
  | some (a,b), some (c,d) =>
    if a < c then some (a,b) else if c < a then some (c,d)
    else some (a, min cap (b+d))

def pay (k : Nat) : Score → Score
  | none => none
  | some (a,b) => some (k+a,b)

theorem merge_assoc (x y z : Score) : merge (merge x y) z = merge x (merge y z) := by
  have mn (w : Score) : merge w none = w := by cases w <;> rfl
  have nm (w : Score) : merge none w = w := by cases w <;> rfl
  rcases x with _ | ⟨a,b⟩
  · rw [nm,nm]
  rcases y with _ | ⟨c,d⟩
  · rw [mn,nm]
  rcases z with _ | ⟨e,f⟩
  · rw [mn,mn]
  rcases Nat.lt_trichotomy a c with h₁ | h₁ | h₁ <;>
    rcases Nat.lt_trichotomy a e with h₂ | h₂ | h₂ <;>
    rcases Nat.lt_trichotomy c e with h₃ | h₃ | h₃ <;>
    try omega
  all_goals
    simp (disch := omega) only [merge, if_pos, if_neg, Option.some.injEq, Prod.mk.injEq, true_and]
    all_goals omega

theorem pay_merge (k : Nat) (x y : Score) :
    pay k (merge x y) = merge (pay k x) (pay k y) := by
  rcases x with _ | ⟨a,b⟩ <;> rcases y with _ | ⟨c,d⟩ <;> simp [merge, pay]
  by_cases ac : a < c <;> by_cases ca : c < a <;> simp [ac,ca]

theorem pay_comm (k j : Nat) (x : Score) : pay k (pay j x) = pay j (pay k x) := by
  rcases x with _ | ⟨a,b⟩ <;> simp [pay, Nat.add_left_comm]

def collect {α : Type} (l : List α) (f : α → Score) : Score :=
  l.foldr (fun x a => merge (f x) a) none

theorem pay_collect {α : Type} (k : Nat) (l : List α) (f : α → Score) :
    pay k (collect l f) = collect l (fun a => pay k (f a)) := by
  unfold collect
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.foldr_cons, pay_merge, ih]

variable {m : Nat}

def summary (a : List (Word m)) : Score :=
  collect a (fun w => some (weight w, 1))

@[simp] theorem summary_nil : summary ([] : List (Word m)) = none := rfl

theorem summary_cons (w : Word m) (a : List (Word m)) :
    summary (w :: a) = merge (some (weight w, 1)) (summary a) := rfl

theorem summary_append (a b : List (Word m)) :
    summary (a ++ b) = merge (summary a) (summary b) := by
  induction a with
  | nil => simp only [List.nil_append, summary_nil]; cases summary b <;> rfl
  | cons x xs ih => rw [List.cons_append, summary_cons, ih, summary_cons, merge_assoc]

theorem summary_flatMap {α : Type} (l : List α) (p : α → List (Word m)) :
    summary (l.flatMap p) = collect l (fun a => summary (p a)) := by
  unfold collect
  induction l with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons, summary_append, ih, List.foldr_cons]

theorem summary_extend (x : BitVec m) (l : List (Word m)) :
    summary (l.map (x :: ·)) = pay (pop x) (summary l) := by
  induction l with
  | nil => rfl
  | cons w ws ih =>
    rw [List.map_cons, summary_cons, summary_cons, ih, pay_merge]
    rfl

theorem summary_none (a : List (Word m)) : summary a = none → a = [] := by
  cases a with
  | nil => simp
  | cons x xs =>
    rw [summary_cons]
    rcases summary xs with _ | ⟨g,c⟩
    · simp [merge]
    · simp only [merge]; split <;> simp; split <;> simp

def multiplicity (a : List (Word m)) (k : Nat) : Nat :=
  a.countP (fun w => weight w == k)

theorem summary_spec (a : List (Word m)) (g c : Nat) :
    summary a = some (g,c) →
    (∀ w ∈ a, g ≤ weight w) ∧ min cap (multiplicity a g) = c := by
  induction a generalizing g c with
  | nil => simp
  | cons w r ih =>
    rw [summary_cons]
    cases hr : summary r with
    | none =>
      have h := summary_none r hr
      subst r
      simp [merge, multiplicity, List.countP_cons, cap]
      intros; subst_vars; simp; decide
    | some t =>
      rcases t with ⟨u,v⟩
      obtain ⟨bound,ct⟩ := ih u v hr
      simp only [merge]
      split
      next h =>
        intro he
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj he)
        have empty : multiplicity r (weight w) = 0 := by
          apply List.countP_eq_zero.mpr
          intro x hx
          simp only [beq_iff_eq]
          have := bound x hx
          omega
        constructor
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | inr'
          · exact Nat.le_refl _
          · exact Nat.le_trans (Nat.le_of_lt h) (bound x inr')
        · unfold multiplicity at *
          rw [List.countP_cons, empty]
          simp [cap]; decide
      next h =>
        split
        next h' =>
          intro he
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj he)
          constructor
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | inr'
            · exact Nat.le_of_lt h'
            · exact bound x inr'
          · unfold multiplicity at *
            rw [List.countP_cons]
            simp [Nat.ne_of_gt h', ct]
        next h' =>
          have eq : u = weight w := by omega
          subst u
          intro he
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj he)
          constructor
          · simpa using bound
          · unfold multiplicity at *
            rw [List.countP_cons]
            simp only [beq_self_eq_true, ↓reduceIte]
            omega

end Grid
