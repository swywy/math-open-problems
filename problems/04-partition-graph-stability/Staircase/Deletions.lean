import Staircase.Counting

/-! An upper pair of staircases. All vertices directly below it are obtained
by deleting a corner. Their labels consist only of two columns. -/
namespace Staircase
open YoungDiagram Finset
noncomputable section
variable {q m n : ℕ}

def column (k : ℕ) : Shape :=
  box k (fun i j => i<k ∧ j=0) (by intros; omega)

@[simp] lemma mem_column {i j k : ℕ} :
    (i,j) ∈ column k ↔ i<k ∧ j=0 := by
  rw [column,mem_box]; omega

@[simp] lemma card_column (k : ℕ) : (column k).card = k := by
  have : (column k).cells = (range k).image (fun i => (i,0)) := by
    ext ⟨i,j⟩
    simp [and_left_comm,eq_comm]
  unfold YoungDiagram.card
  rw [this,card_image_of_injective,card_range]
  exact fun _ _ h => congrArg Prod.fst h

@[simp] lemma column_height (k : ℕ) : (column k).colLen 0 = k := by
  have e : ∀ i, i < (column k).colLen 0 ↔ i < k := by
    intro i; rw [← mem_iff_lt_colLen,mem_column]; simp
  have := e k; have := e ((column k).colLen 0)
  omega

@[simp] lemma column_join (i j : ℕ) : column i ⊔ column j = column (max i j) := by
  apply SetLike.ext
  rintro ⟨u,v⟩
  simp only [mem_sup,mem_column]
  omega

lemma column_inj {i j : ℕ} (e : column i = column j) : i=j := by
  simpa only [card_column] using congrArg YoungDiagram.card e

def slit (m : ℕ) (i : Fin (m+1)) : Twin := (column i.val, column (m-i.val))

@[simp] lemma slit_wt (i : Fin (m+1)) : wt (slit m i) = m := by
  simp only [wt,slit,card_column]
  omega

@[simp] lemma nil_wt : wt ⊥ = 0 := rfl

lemma slit_join (i j : Fin (m+1)) : wt (slit m i ⊔ slit m j) = m+1 ↔
    i.val + 1 = j.val ∨ j.val + 1 = i.val := by
  simp only [wt,slit,Prod.fst_sup,Prod.snd_sup,column_join,card_column]
  omega

lemma slit_inj {i j : Fin (m+1)} (e : slit m i = slit m j) : i=j :=
  Fin.ext (column_inj (congrArg Prod.fst e))

lemma slit_le (i : Fin (m+1)) : build m (slit m i) ≤ stair (m+1) := by
  rintro ⟨u,v⟩ hx
  change (u,v) ∈ build m (slit m i) at hx
  change (u,v) ∈ stair (m+1)
  simp only [mem_build,slit,mem_column] at hx
  rw [mem_stair]
  omega

lemma slit_miss (i : Fin (m+1)) : (i.val,m-i.val) ∉ build m (slit m i) := by
  apply (gap_ht (by omega : i.val + (m-i.val) = m)).mpr
  simp [slit]

@[simp] lemma build_nil (k : ℕ) : build k ⊥ = stair k := by
  apply SetLike.ext
  rintro ⟨i,j⟩
  simp [mem_build]

namespace Upper

variable (t : Top q (m+1) (n+1))

/-- Delete one corner in the first staircase. -/
def left (t : Top q (m+1) (n+1)) (i : Fin (m+1)) : Label q where
  a := m
  b := n+1
  L := slit m i
  R := ⊥
  prof := by have h := t.1; omega
  area := by
    have h := t.2
    rw [T_succ m] at h
    rw [slit_wt,nil_wt]
    omega

/-- Delete one corner in the second staircase. -/
def right (t : Top q (m+1) (n+1)) (j : Fin (n+1)) : Label q where
  a := m+1
  b := n
  L := ⊥
  R := slit n j
  prof := by have h := t.1; omega
  area := by
    have h := t.2
    rw [T_succ n] at h
    rw [slit_wt,nil_wt]
    omega

lemma left_le (i : Fin (m+1)) : (left t i).draw ≤ stairs (m+1) (n+1) :=
  ⟨slit_le i,(build_nil (n+1)).le⟩

lemma right_le (j : Fin (n+1)) : (right t j).draw ≤ stairs (m+1) (n+1) :=
  ⟨(build_nil (m+1)).le,slit_le j⟩

lemma left_inj : Function.Injective (left t) := by
  intro i j h
  exact slit_inj (congrArg Label.L h)

lemma right_inj : Function.Injective (right t) := by
  intro i j h
  exact slit_inj (congrArg Label.R h)

lemma different (i : Fin (m+1)) (j : Fin (n+1)) : left t i ≠ right t j := by
  intro h
  have : m = m+1 := congrArg Label.a h
  omega

lemma ref_left (i j : Fin (m+1)) :
    (left t i).Ref (left t j) ↔ (i.val+1=j.val ∨ j.val+1=i.val) := by
  simp only [Label.Ref,left,sup_idem,slit_wt,nil_wt,add_zero,true_and,slit_join]

lemma ref_right (i j : Fin (n+1)) :
    (right t i).Ref (right t j) ↔ (i.val+1=j.val ∨ j.val+1=i.val) := by
  simp only [Label.Ref,right,sup_idem,slit_wt,nil_wt,zero_add,true_and,slit_join]

lemma no_cross_ref (i : Fin (m+1)) (j : Fin (n+1)) :
    ¬(left t i).Ref (right t j) ∧ ¬(right t j).Ref (left t i) := by
  simp [Label.Ref,left,right]

include t in
lemma not_full (x : Label q) : ¬stairs (m+1) (n+1) ≤ x.draw := by
  intro h
  have e := wt_mono h
  rw [wt_stairs,t.2,Label.draw_wt] at e
  omega

include t in
lemma join_iff {x y : Label q}
    (hx : x.draw ≤ stairs (m+1) (n+1)) (hy : y.draw ≤ stairs (m+1) (n+1)) :
    x.draw ⊔ y.draw = stairs (m+1) (n+1) ↔ x ≠ y := by
  constructor
  · rintro he rfl
    rw [sup_idem] at he
    exact not_full t x he.ge
  · intro g
    have hne : x.draw ≠ y.draw := fun h => g (Label.draw_injective h)
    have hgt := wt_sup_gt (x.draw_wt.trans y.draw_wt.symm) hne
    apply wt_rigid (sup_le hx hy)
    rw [wt_stairs,t.2]
    rw [Label.draw_wt] at hgt
    omega

lemma hit_all {X : Shape} (h : ∀ i : Fin (m+1), (i.val,m-i.val) ∈ X) :
    stair (m+1) ≤ X := by
  rintro ⟨i,j⟩ hp
  have hh := mem_stair.mp (show (i,j) ∈ stair (m+1) from hp)
  exact X.up_left_mem (le_refl i) (show j ≤ m-i by omega) (h ⟨i,by omega⟩)

/-- No other vertex is below the given upper pair. If two drawings miss
the same corner, their union still misses it, forcing equality. -/
lemma exhaustive {x : Label q} (hx : x.draw ≤ stairs (m+1) (n+1)) :
    (∃ i, left t i = x) ∨ (∃ j, right t j = x) := by
  by_contra! g
  apply not_full t x
  constructor
  · apply hit_all
    intro i
    have e := (join_iff t (left_le t i) hx).mpr (g.1 i)
    have hp : (i.val,m-i.val) ∈ (stairs (m+1) (n+1)).1 :=
      mem_stair.mpr (by omega)
    rw [← e,Prod.fst_sup,mem_sup] at hp
    exact hp.resolve_left (slit_miss i)
  · apply hit_all
    intro j
    have e := (join_iff t (right_le t j) hx).mpr (g.2 j)
    have hp : (j.val,n-j.val) ∈ (stairs (m+1) (n+1)).2 :=
      mem_stair.mpr (by omega)
    rw [← e,Prod.snd_sup,mem_sup] at hp
    exact hp.resolve_left (slit_miss j)

end Upper
end
end Staircase
