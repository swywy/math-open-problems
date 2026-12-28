import Proof

/-!
Rephrase the result without masks. A subset is its Bool-valued indicator
on natural coordinate pairs, required to vanish off the m-by-n rectangle.
A cell is dominated exactly when some selected point has L1 distance ≤ 1.
-/

namespace Grid.Coordinates

abbrev Selection := Nat → Nat → Bool

def inside (m n : Nat) (S : Selection) : Prop :=
  ∀ i j, S i j = true → i < m ∧ j < n

def covered (S : Selection) (i j : Nat) : Prop :=
  ∃ x y : Nat, S x y = true ∧ (x-i) + (i-x) + (y-j) + (j-y) ≤ 1

def dominating (m n : Nat) (S : Selection) : Prop :=
  inside m n S ∧ ∀ i j, i < m → j < n → covered S i j

def vertices (m n : Nat) : List (Nat × Nat) :=
  (List.range n).flatMap (fun j => (List.range m).map (fun i => (i,j)))

def card (m n : Nat) (S : Selection) : Nat :=
  (vertices m n).countP (fun a => S a.1 a.2)

def Result (m n g z : Nat) : Prop :=
  (∀ S, dominating m n S → g ≤ card m n S) ∧ 0 < z ∧
  ∃ a : List Selection, a.Nodup ∧ a.length = z ∧
    ∀ S, S ∈ a ↔ dominating m n S ∧ card m n S = g

variable {m n : Nat}

theorem covered_iff (S : Selection) (i j : Nat) :
    covered S i j ↔
      (S i j || (decide (0<i) && S (i-1) j) ||
       S (i+1) j || (decide (0<j) && S i (j-1)) || S i (j+1)) = true := by
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨x,y,hs,he⟩
    have hc : (x=i ∧ y=j) ∨ (x=i-1 ∧ 0<i ∧ y=j) ∨
        (x=i+1 ∧ y=j) ∨ (x=i ∧ 0<j ∧ y=j-1) ∨ (x=i ∧ y=j+1) := by omega
    rcases hc with ⟨rfl,rfl⟩ | ⟨rfl,h,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,h,rfl⟩ | ⟨rfl,rfl⟩ <;>
      simp [*]
  · rintro ((((h | ⟨hi,h⟩) | h) | ⟨hj,h⟩) | h)
    · exact ⟨i,j,h,by omega⟩
    · exact ⟨i-1,j,h,by omega⟩
    · exact ⟨i+1,j,h,by omega⟩
    · exact ⟨i,j-1,h,by omega⟩
    · exact ⟨i,j+1,h,by omega⟩

def column (w : Word m) (j : Nat) := w[j]?.getD 0

def prev (l : BitVec m) (w : Word m) : Nat → BitVec m
  | 0 => l
  | j+1 => column w j

def view (w : Word m) : Selection := fun i j => (column w j).getLsbD i

@[simp] theorem column_zero (w : Word m) : column w 0 = w.headD 0 := by
  cases w <;> rfl

theorem fits_columns (l : BitVec m) (w : Word m) :
    fits l w ↔ ∀ j, j < w.length →
      covers (prev l w j) (column w j) (column w (j+1)) := by
  induction w generalizing l with
  | nil => simp [fits]
  | cons x w ih =>
    rw [fits,ih]
    constructor
    · rintro ⟨h,g⟩ j hj
      cases j with
      | zero =>
        change covers l x (column w 0)
        rwa [column_zero]
      | succ j =>
        have b : prev l (x :: w) (j+1) = prev x w j := by cases j <;> rfl
        rw [b]
        exact g j (Nat.lt_of_succ_lt_succ hj)
    · intro h
      constructor
      · rw [← column_zero]
        exact h 0 (by simp)
      · intro j hj
        have b : prev l (x :: w) (j+1) = prev x w j := by cases j <;> rfl
        have e := h (j+1) (Nat.succ_lt_succ hj)
        rw [b] at e
        exact e

theorem view_inside (w : Word m) : inside m w.length (view w) := by
  intro i j h
  constructor
  · by_cases e : i < m
    · exact e
    · unfold view at h
      rw [BitVec.getLsbD_ge _ _ (by omega)] at h
      contradiction
  · by_cases e : j < w.length
    · exact e
    · unfold view column at h
      rw [List.getElem?_eq_none (by omega)] at h
      have z : (0 : BitVec m).getLsbD i = false := BitVec.getLsbD_zero
      exact False.elim (Bool.noConfusion (h.symm.trans z))

theorem view_dom (w : Word m) : dominates w ↔ dominating m w.length (view w) := by
  rw [dominates, fits_columns, dominating, and_iff_right (view_inside w)]
  have left (i j : Nat) : (prev 0 w j).getLsbD i =
      (decide (0 < j) && view w i (j-1)) := by
    cases j with
    | zero => exact BitVec.getLsbD_zero (w:=m) (i:=i)
    | succ j => simp [prev,view]
  constructor
  · intro h i j hi hj
    rw [covered_iff,← left]
    exact h j hj i hi
  · intro h j hj i hi
    rw [left]
    exact (covered_iff _ _ _).mp (h i j hi hj)

theorem view_weight (w : Word m) : card m w.length (view w) = weight w := by
  induction w with
  | nil => simp [card,vertices,weight]
  | cons a w ih =>
    unfold card vertices at ih ⊢
    rw [List.length_cons,List.range_succ_eq_map,List.flatMap_cons,
      List.countP_append,List.countP_map, List.flatMap_map, weight]
    rw [List.countP_flatMap] at ih ⊢
    simp only [List.countP_map,Function.comp_def] at *
    exact congrArg (pop a + ·) ih

theorem view_inj {u v : Word m} (len : u.length = v.length) (eq : view u = view v) :
    u = v := by
  apply List.ext_getElem len
  intro j hu hv
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  have h := congrFun (congrFun eq i) j
  simpa only [view,column,List.getElem?_eq_getElem hu,List.getElem?_eq_getElem hv,
    Option.getD_some] using h

def makeCol (f : Nat → Bool) : (a : Nat) → BitVec a
  | 0 => 0
  | a+1 => BitVec.cons (f a) (makeCol f a)

theorem makeCol_spec (f : Nat → Bool) (i : Nat) (hi : i<m) :
    (makeCol f m).getLsbD i = f i := by
  induction m with
  | zero => omega
  | succ a ih =>
    rw [makeCol,BitVec.getLsbD_cons]
    split
    next h => rw [h]
    next => exact ih (by omega)

theorem view_surj {S : Selection} (h : inside m n S) :
    ∃ w : Word m, w.length = n ∧ view w = S := by
  let w : Word m := List.ofFn (fun j : Fin n => makeCol (fun i => S i j.val) m)
  have len : w.length = n := List.length_ofFn
  refine ⟨w,len,?_⟩
  funext i j
  by_cases r : i<m ∧ j<n
  · unfold view column w
    rw [List.getElem?_ofFn,dif_pos r.2]
    exact makeCol_spec _ i r.1
  · apply Bool.eq_iff_iff.mpr
    constructor
    · intro t
      have hw := view_inside w i j t
      rw [len] at hw
      contradiction
    · intro t
      exact False.elim (r (h i j t))

theorem from_words {g z : Nat} (h : Dominion m n g z) : Result m n g z := by
  obtain ⟨lb,pos,l,nd,len,hl⟩ := h
  have aux (w : Word m) (hw : w.length=n) :
      (dominates w ↔ dominating m n (view w)) ∧ card m n (view w) = weight w := by
    subst n
    exact ⟨view_dom w, view_weight w⟩
  refine ⟨?_,pos,l.map view,?_,by rw [List.length_map,len],?_⟩
  · intro S hs
    obtain ⟨w,hw,rfl⟩ := view_surj hs.1
    rw [(aux w hw).2]
    exact lb w hw ((aux w hw).1.mpr hs)
  · rw [List.Nodup,List.pairwise_map]
    apply nd.imp_of_mem
    intro u v hu hv ne e
    exact ne (view_inj (((hl u).mp hu).1.trans ((hl v).mp hv).1.symm) e)
  · intro S
    rw [List.mem_map]
    constructor
    · rintro ⟨w,hw,rfl⟩
      obtain ⟨len',d,g'⟩ := (hl w).mp hw
      exact ⟨(aux w len').1.mp d, (aux w len').2.trans g'⟩
    · rintro ⟨hd,hg⟩
      obtain ⟨w,hw,rfl⟩ := view_surj hd.1
      exact ⟨w,(hl _).mpr ⟨hw,(aux w hw).1.mpr hd,(aux w hw).2.symm.trans hg⟩,rfl⟩

/-- Fully coordinate-based form of Conjecture 1 and the three optimum sizes. -/
theorem conjecture1 (k : Nat) (hk : 1 ≤ k) :
    Result 5 (5*k+1) (6*k+2) (if k = 1 then 13 else 8) ∧
    Result 6 (7*k+1) (10*k+2) 2 ∧ Result 7 (3*k+1) (5*k+2) 2 :=
  ⟨from_words (width5 k hk),from_words (width6 k hk),from_words (width7 k hk)⟩

#print axioms conjecture1

end Grid.Coordinates
