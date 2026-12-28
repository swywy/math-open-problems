import Grid

/-! Gluing and a finite cardinality argument. No reference to the DP. -/

namespace Grid

variable {m : Nat}

theorem extend_cover (l x r : BitVec m) (h : covers l x 0) : covers l x r := by
  intro i hi
  specialize h i hi
  have z : (0 : BitVec m).getLsbD i = false := BitVec.getLsbD_zero
  rw [z, Bool.or_false] at h
  rw [h, Bool.true_or]

/-- Two dominated words, overlapped on an identical column, still dominate. -/
theorem glue (u v : Word m) (l x : BitVec m)
    (h : fits l (u ++ [x])) (h' : dominates (x :: v)) :
    fits l (u ++ (x :: v)) := by
  induction u generalizing l with
  | nil =>
    have h1 : covers l x 0 := h.1
    have h2 : fits x v := h'.2
    exact ⟨extend_cover _ _ _ h1,h2⟩
  | cons a u ih =>
    have head : (u ++ (x :: v)).headD 0 = (u ++ [x]).headD 0 := by
      cases u <;> rfl
    rw [List.cons_append, fits] at h ⊢
    rw [head]
    exact ⟨h.1, ih _ h.2⟩

theorem weight_append (u v : Word m) : weight (u ++ v) = weight u + weight v := by
  induction u with
  | nil => simp [weight]
  | cons a u ih => simp [weight, ih, Nat.add_assoc]

/-- Boolean implementation of the explicit domination test for short words. -/
def valid (l : BitVec m) : Word m → Bool
  | [] => true
  | x :: w => (holes x (w.headD 0) &&& (~~~l) == 0) && valid x w

theorem valid_iff (l : BitVec m) (w : Word m) : valid l w = true ↔ fits l w := by
  induction w generalizing l with
  | nil => simp [fits, valid]
  | cons x w ih =>
    rw [valid, fits, Bool.and_eq_true, beq_iff_eq, covers_iff, ih]

/-- A chain with k+1 blocks. Direction d reverses after each block, l and
r affect only the two outer ends. The shared mask is counted just once. -/
structure Rule (m p q : Nat) where
  first : Bool → BitVec m
  part : Bool → Bool → Word m
  last : Bool → Bool → Bool → Word m
  size_part : ∀ d l, (part d l).length = p ∧ weight (part d l) = q
  size_last : ∀ d l r, (last d l r).length = p+1 ∧ weight (last d l r) = q+2
  cover_part : ∀ d l, valid 0 (part d l ++ [first (!d)]) = true
  cover_last : ∀ d l r, valid 0 (last d l r) = true
  head_part : ∀ d, (part d false).head? = some (first d)
  head_last : ∀ d r, (last d false r).head? = some (first d)

namespace Rule
variable {p q : Nat} (R : Rule m p q)

def chain : Nat → Bool → Bool → Bool → Word m
  | 0,d,l,r => R.last d l r
  | k+1,d,l,r => R.part d l ++ chain k (!d) false r

theorem start (k : Nat) (d r : Bool) :
    ∃ v, R.chain k d false r = R.first d :: v := by
  cases k with
  | zero =>
    rw [chain]
    have h := R.head_last d r
    cases he : R.last d false r with
    | nil => simp [he] at h
    | cons x v =>
      rw [he,List.head?_cons,Option.some.injEq] at h
      exact ⟨v,by rw [h]⟩
  | succ k =>
    rw [chain]
    have h := R.head_part d
    cases he : R.part d false with
    | nil => simp [he] at h
    | cons x v =>
      rw [he,List.head?_cons,Option.some.injEq] at h
      exact ⟨_,by rw [h,List.cons_append]⟩

theorem sound (k : Nat) (d l r : Bool) :
    (R.chain k d l r).length = p*(k+1)+1 ∧
    dominates (R.chain k d l r) ∧ weight (R.chain k d l r) = q*(k+1)+2 := by
  induction k generalizing d l r with
  | zero =>
    rw [chain,Nat.mul_one,Nat.mul_one]
    exact ⟨(R.size_last d l r).1, (valid_iff _ _).mp (R.cover_last d l r),
      (R.size_last d l r).2⟩
  | succ k ih =>
    obtain ⟨a,b,c⟩ := ih (!d) false r
    rw [chain,List.length_append,weight_append,(R.size_part d l).1,
      (R.size_part d l).2,a,c,Nat.mul_succ p (k+1),Nat.mul_succ q (k+1)]
    refine ⟨by omega,?_,by omega⟩
    obtain ⟨v,hv⟩ := R.start k (!d) r
    rw [hv] at b ⊢
    exact glue _ _ _ _ ((valid_iff _ _).mp (R.cover_part d l)) b

end Rule

theorem nodup_size {α : Type} [BEq α] [LawfulBEq α] (l r : List α)
    (hl : l.Nodup) (sub : ∀ x ∈ l, x ∈ r) : l.length ≤ r.length := by
  induction l generalizing r with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ne,h⟩ := List.nodup_cons.mp hl
    have ha := sub a List.mem_cons_self
    have hs : ∀ x ∈ l, x ∈ r.erase a := by
      intro x hx
      have he : x ≠ a := by rintro rfl; exact ne hx
      exact (List.mem_erase_of_ne he).mpr (sub x (List.mem_cons_of_mem a hx))
    have hi := ih _ h hs
    rw [List.length_erase_of_mem ha] at hi
    have hp := List.length_pos_of_mem ha
    rw [List.length_cons]
    omega

/-- Once all candidates are distinct, feasible, optimal and of the right
number, no other minimum word exists. -/
theorem exhaustive {n g z : Nat} (h : Dominion m n g z)
    (l : List (Word m)) (hn : l.Nodup) (len : l.length = z)
    (ok : ∀ w ∈ l, w.length = n ∧ dominates w ∧ weight w = g) :
    ∀ w, w ∈ l ↔ w.length = n ∧ dominates w ∧ weight w = g := by
  obtain ⟨_,_,all,_,size,iff⟩ := h
  intro w
  refine ⟨ok w, ?_⟩
  intro hw
  apply Classical.byContradiction
  intro missing
  have nd := List.nodup_cons.mpr ⟨missing,hn⟩
  have le := nodup_size (w :: l) all nd (by
    intro x hx
    apply (iff x).mpr
    rcases List.mem_cons.mp hx with rfl | inl'
    · exact hw
    · exact ok _ inl')
  rw [List.length_cons] at le
  omega

end Grid
