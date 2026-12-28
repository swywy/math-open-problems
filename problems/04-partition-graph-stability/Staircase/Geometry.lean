import Staircase.Arithmetic
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Set.Card
import Mathlib.Data.Finite.Card

/-! Ferrers geometry in mathlib's zero-based coordinates. -/
namespace Staircase
open YoungDiagram Finset
open scoped symmDiff

abbrev Shape := YoungDiagram
abbrev Cell := ℕ × ℕ

/-- Number of distinct positive row lengths, literally as in the question. -/
def d (X : Shape) : ℕ := X.rowLens.toFinset.card

/-- Cell symmetric difference. -/
def D (X Y : Shape) : ℕ := (X.cells ∆ Y.cells).card

lemma card_mono {X Y : Shape} (h : X ≤ Y) : X.card ≤ Y.card :=
  Finset.card_le_card (cells_subset_iff.mpr h)

lemma eq_by_card {X Y : Shape} (h : X ≤ Y) (e : Y.card ≤ X.card) : X = Y :=
  YoungDiagram.ext (Finset.eq_of_subset_of_card_le (cells_subset_iff.mpr h) e)

lemma D_balance (X Y : Shape) :
    D X Y + X.card + Y.card = 2 * (X ⊔ Y).card := by
  have hd : Disjoint (X.cells \ Y.cells) (Y.cells \ X.cells) := by
    exact disjoint_left.mpr fun _ h g => (mem_sdiff.mp h).2 (mem_sdiff.mp g).1
  unfold D
  rw [show X.cells ∆ Y.cells = (X.cells \ Y.cells) ∪ (Y.cells \ X.cells) by rfl,
      card_union_of_disjoint hd]
  have a := card_sdiff_add_card_inter X.cells Y.cells
  have b := card_sdiff_add_card_inter Y.cells X.cells
  rw [inter_comm] at b
  have c := card_union_add_card_inter X.cells Y.cells
  unfold YoungDiagram.card
  rw [cells_sup]
  omega

lemma row_bound (X : Shape) (i : ℕ) : X.rowLen i ≤ X.card := by
  rw [rowLen_eq_card]
  exact card_le_card (show X.row i ⊆ X.cells from fun _ h => (mem_row_iff.mp h).1)

lemma col_bound (X : Shape) (j : ℕ) : X.colLen j ≤ X.card := by
  rw [colLen_eq_card]
  exact card_le_card (show X.col j ⊆ X.cells from fun _ h => (mem_col_iff.mp h).1)

lemma mem_bound {X : Shape} {i j : ℕ} (h : (i,j) ∈ X) :
    i < X.card ∧ j < X.card :=
  ⟨lt_of_lt_of_le (mem_iff_lt_colLen.mp h) (col_bound X j),
   lt_of_lt_of_le (mem_iff_lt_rowLen.mp h) (row_bound X i)⟩

lemma rowcol (X : Shape) (i j : ℕ) : j < X.rowLen i ↔ i < X.colLen j :=
  mem_iff_lt_rowLen.symm.trans mem_iff_lt_colLen

lemma col0 (X : Shape) {i j : ℕ} (h : (i,j) ∈ X) : i < X.colLen 0 :=
  mem_iff_lt_colLen.mp (X.up_left_mem le_rfl (Nat.zero_le j) h)

/-- All shapes of bounded area form a finite set. -/
lemma finite_shapes (n : ℕ) : {X : Shape | X.card ≤ n}.Finite := by
  apply Set.Finite.of_injOn (f := YoungDiagram.cells) (t := ↑((range n ×ˢ range n).powerset))
  · rintro X (h : X.card ≤ n)
    apply mem_powerset.mpr
    rintro ⟨i,j⟩ hx
    have h' := mem_bound (X:=X) (i:=i) (j:=j) hx
    exact mem_product.mpr ⟨mem_range.mpr (lt_of_lt_of_le h'.1 h),
      mem_range.mpr (lt_of_lt_of_le h'.2 h)⟩
  · exact fun _ _ _ _ he => YoungDiagram.ext he
  · exact finite_toSet _

/-- A removable corner has no cell immediately below or to its right. -/
def corners (X : Shape) : Finset Cell :=
  X.cells.filter fun p => (p.1+1,p.2) ∉ X ∧ (p.1,p.2+1) ∉ X

lemma corner_iff {X : Shape} {i j : ℕ} : (i,j) ∈ corners X ↔
    (i,j) ∈ X ∧ (i+1,j) ∉ X ∧ (i,j+1) ∉ X := by
  simp only [corners, mem_filter, mem_cells]

lemma corner_dims {X : Shape} {i j : ℕ} : (i,j) ∈ corners X ↔
    X.rowLen i = j+1 ∧ X.colLen j = i+1 := by
  rw [corner_iff]
  have := rowcol X i j
  rw [mem_iff_lt_rowLen,mem_iff_lt_colLen,mem_iff_lt_rowLen]
  omega

lemma corner_trans {X : Shape} {i j : ℕ} :
    (i,j) ∈ corners X.transpose ↔ (j,i) ∈ corners X := by
  rw [corner_dims,corner_dims,rowLen_transpose,colLen_transpose,and_comm]

lemma corners_card (X : Shape) : (corners X).card = d X := by
  unfold d
  refine card_bij (fun p _ => p.2+1) ?_ ?_ ?_
  · rintro ⟨i,j⟩ hp
    have hh := (corner_dims.mp hp).1
    apply List.mem_toFinset.mpr
    apply List.mem_iff_getElem.mpr
    have hi : i < X.rowLens.length := by
      rw [length_rowLens]; exact col0 X (corner_iff.mp hp).1
    exact ⟨i, hi, get_rowLens.trans hh⟩
  · rintro ⟨i,j⟩ hp ⟨k,l⟩ hq he
    change j+1 = l+1 at he
    have : l = j := by omega
    subst l
    have h₁ := (corner_dims.mp hp).2
    have h₂ := (corner_dims.mp hq).2
    exact Prod.ext (by simpa using h₁.symm.trans h₂) rfl
  · intro n hn
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hn)
    rw [get_rowLens] at he
    have hn0 := pos_of_mem_rowLens X n (List.mem_toFinset.mp hn)
    cases n with
    | zero => omega
    | succ j =>
      let k := X.colLen j - 1
      have hij : i < X.colLen j := (rowcol X _ _).mp (by omega)
      have hik : i ≤ k := by unfold k; omega
      have hkj : X.colLen j = k+1 := by unfold k at *; omega
      have hkj' : j < X.rowLen k := (rowcol X _ _).mpr (by omega)
      have hkl := X.rowLen_anti i k hik
      exact ⟨(k,j), corner_dims.mpr ⟨by omega,hkj⟩,rfl⟩

lemma d_trans (X : Shape) : d X.transpose = d X := by
  rw [← corners_card, ← corners_card]
  refine card_bij (fun p _ => p.swap) ?_ ?_ ?_
  · rintro ⟨i,j⟩ hp; exact corner_trans.mp hp
  · exact fun _ _ _ _ e => Prod.swap_injective e
  · rintro ⟨i,j⟩ hp
    exact ⟨(j,i),corner_trans.mpr hp,rfl⟩

/-- A missing cell assigns each corner either a row above it or a column to its left. -/
def code (u : ℕ) (p : Cell) : ℕ := if p.1 < u then p.1 else u+p.2

lemma code_card (X : Shape) (u : ℕ) : ((corners X).image (code u)).card = d X := by
  rw [← corners_card]
  apply card_image_of_injOn
  rintro ⟨i,j⟩ hp ⟨k,l⟩ hq he
  obtain ⟨hi,hj⟩ := corner_dims.mp (show (i,j) ∈ corners X from hp)
  obtain ⟨hk,hl⟩ := corner_dims.mp (show (k,l) ∈ corners X from hq)
  simp only [code] at he
  by_cases h : i < u
  · have e : i = k := by split_ifs at he <;> omega
    subst k; exact Prod.ext rfl (by simpa using hi.symm.trans hk)
  · have e : j = l := by split_ifs at he <;> omega
    subst l; exact Prod.ext (by simpa using hj.symm.trans hl) rfl

lemma code_subset {X : Shape} {u v : ℕ} (g : (u,v) ∉ X) :
    (corners X).image (code u) ⊆ range (u+v) := by
  intro a ha
  obtain ⟨⟨i,j⟩,hp,rfl⟩ := mem_image.mp ha
  have h : i < u ∨ j < v := by
    by_contra! bad
    exact g (X.up_left_mem bad.1 bad.2 (corner_iff.mp hp).1)
  simp only [mem_range, code]
  split <;> omega

lemma d_le_gap {X : Shape} {u v : ℕ} (g : (u,v) ∉ X) : d X ≤ u+v := by
  simpa only [code_card,card_range] using card_le_card (code_subset g)

lemma row_drop {X : Shape} {u v : ℕ} (g : (u,v) ∉ X) (e : d X = u+v)
    {i : ℕ} (hi : i < u) : X.rowLen (i+1) < X.rowLen i := by
  have he := eq_of_subset_of_card_le (code_subset g)
    (by rw [card_range,code_card,e])
  have hm : i ∈ (corners X).image (code u) := he.symm ▸ mem_range.mpr (by omega)
  obtain ⟨⟨k,j⟩,hp,hk⟩ := mem_image.mp hm
  simp only [code] at hk
  have : k = i := by split at hk <;> omega
  subst k
  obtain ⟨h,h',_⟩ := corner_iff.mp hp
  rw [mem_iff_lt_rowLen] at h h'
  omega

lemma col_drop {X : Shape} {u v : ℕ} (g : (u,v) ∉ X) (e : d X = u+v)
    {j : ℕ} (hj : j < v) : X.colLen (j+1) < X.colLen j := by
  have h := row_drop (X:=X.transpose) (u:=v) (v:=u) (by simpa using g)
    (by rw [d_trans,e,add_comm]) hj
  simpa using h

lemma d_of_cut {X : Shape} {u v : ℕ} (g : (u,v) ∉ X)
    (hr : ∀ i < u, X.rowLen (i+1) < X.rowLen i)
    (hc : ∀ j < v, X.colLen (j+1) < X.colLen j ∧ u < X.colLen j) :
    d X = u+v := by
  have sub : range (u+v) ⊆ (corners X).image (code u) := by
    intro k hk
    have hk' := mem_range.mp hk
    by_cases h : k < u
    · let j := X.rowLen k - 1
      have h' := hr k h
      have hp : (k,j) ∈ corners X := by
        rw [corner_iff,mem_iff_lt_rowLen,mem_iff_lt_rowLen,mem_iff_lt_rowLen]
        unfold j; omega
      exact mem_image.mpr ⟨(k,j),hp,by simp [code,h]⟩
    · let j := k-u
      obtain ⟨h₁,h₂⟩ := hc j (by unfold j; omega)
      let i := X.colLen j - 1
      have hp : (i,j) ∈ corners X := by
        rw [corner_iff,mem_iff_lt_colLen,mem_iff_lt_colLen,mem_iff_lt_colLen]
        unfold i; omega
      have hi : ¬ i < u := by unfold i; omega
      refine mem_image.mpr ⟨(i,j),hp,?_⟩
      simp only [code, if_neg hi]
      unfold j; omega
  simpa only [code_card,card_range] using congrArg Finset.card (Subset.antisymm (code_subset g) sub)

end Staircase
