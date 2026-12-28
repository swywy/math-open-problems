import Coordinates
import Transfer

/-! The exact, uncapped specialization of the transfer proof.
The finite calculations for the series will use this table. The semantic
theorem zeta_spec holds for every width and length, including the empty grid. -/
namespace Grid.Exact

def merge : Score → Score → Score
  | none, y => y
  | x, none => x
  | some (a,b), some (c,d) =>
    if a < c then some (a,b) else if c < a then some (c,d)
    else some (a, b+d)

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

def collect {α : Type} (l : List α) (f : α → Score) : Score :=
  l.foldr (fun x a => merge (f x) a) none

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

theorem summary_spec (a : List (Word m)) (g c : Nat) :
    summary a = some (g,c) →
    (∀ w ∈ a, g ≤ weight w) ∧ multiplicity a g = c := by
  induction a generalizing g c with
  | nil => simp
  | cons w r ih =>
    rw [summary_cons]
    cases hr : summary r with
    | none =>
      have h := summary_none r hr
      subst r
      simp [merge, multiplicity, List.countP_cons, cap]
      intros; subst_vars; simp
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
          simp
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

def advance (A : Square m (List (State m))) (T : Table m) : Table m :=
  tabulate (fun t => pay (pop t.1) (collect (entry A t) (entry T)))

def iterate (A : Square m (List (State m))) : Nat → Table m
  | 0 => seed m
  | n+1 => advance A (iterate A n)

def T (m n : Nat) : Table m := iterate (arcs m) n

def finish (D : Table m) := collect (finals m) (entry D)

def answer (m n : Nat) := finish (T m n)

theorem entry_spec (n : Nat) (t : State m) :
    entry (T m n) t = summary (paths n t) := by
  induction n generalizing t with
  | zero =>
    change entry (seed m) t = _
    rw [seed, entry_tabulate, paths]
    split <;> rfl
  | succ n ih =>
    change entry (advance (arcs m) (T m n)) t = _
    rw [advance, entry_tabulate, arcs_spec, paths]
    split
    next h =>
      rw [summary_extend, summary_flatMap]
      have e : entry (T m n) = (fun a => summary (paths n a)) := funext ih
      rw [e]
    next h => rfl

theorem answer_spec (m n : Nat) : answer m n = summary (complete m n) := by
  unfold answer finish complete
  rw [summary_flatMap]
  have e : entry (T m n) = (fun a => summary (paths n a)) := funext (entry_spec n)
  rw [e]

def ways : Score → Nat
  | none => 0
  | some (_,c) => c

def zeta (m n : Nat) : Nat := ways (answer m n)

theorem nonempty_answer (w : Word m) (a : List (Word m)) :
    ∃ g c, summary (w :: a) = some (g,c) ∧ 0 < c := by
  induction a generalizing w with
  | nil => exact ⟨weight w,1,rfl,by decide⟩
  | cons x xs ih =>
    obtain ⟨g,c,h,hc⟩ := ih x
    rw [summary_cons,h]
    rw [merge]
    split
    · exact ⟨_,1,rfl,by decide⟩
    · split
      · exact ⟨_,_,rfl,hc⟩
      · exact ⟨_,_,rfl,by omega⟩

theorem exists_word (m n : Nat) : ∃ w : Word m, w ∈ complete m n := by
  let S : Coordinates.Selection := fun i j => decide (i<m ∧ j<n)
  have h : Coordinates.dominating m n S := by
    refine ⟨fun i j e => of_decide_eq_true e, ?_⟩
    intro i j hi hj
    exact ⟨i,j,decide_eq_true ⟨hi,hj⟩,by omega⟩
  obtain ⟨w,hw,e⟩ := Coordinates.view_surj h.1
  refine ⟨w, (mem_complete _ _).mpr ⟨hw,?_⟩⟩
  rw [Coordinates.view_dom,hw,e]
  exact h

theorem zeta_spec (m n : Nat) :
    ∃ g, Coordinates.Result m n g (zeta m n) := by
  obtain ⟨w,hw⟩ := exists_word m n
  have hh : ∃ g c, answer m n = some (g,c) ∧ 0 < c := by
    rw [answer_spec]
    cases e : complete m n with
    | nil => simp [e] at hw
    | cons v l => exact nonempty_answer v l
  obtain ⟨g,c,he,hc⟩ := hh
  refine ⟨g, Coordinates.from_words ?_⟩
  unfold zeta
  rw [he,ways]
  rw [answer_spec] at he
  obtain ⟨lo,eq⟩ := summary_spec _ _ _ he
  refine ⟨fun x l d => lo x ((mem_complete _ _).mpr ⟨l,d⟩), hc, ?_⟩
  refine ⟨(complete m n).filter (fun x => weight x == g),
    (complete_nodup m n).filter _, ?_, ?_⟩
  · rwa [multiplicity,List.countP_eq_length_filter] at eq
  · intro v
    simp only [List.mem_filter,mem_complete,beq_iff_eq,and_assoc]

#print axioms zeta_spec

end Grid.Exact
