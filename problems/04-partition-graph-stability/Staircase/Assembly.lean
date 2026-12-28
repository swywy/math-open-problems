import Staircase.Geometry

/-! Staircases and extension diagrams. Every cell outside the base is placed
by using its depth relative to the first outer anti-diagonal. -/
namespace Staircase
open YoungDiagram Finset
noncomputable section

/-- Two-variable, bounded downset constructor. -/
def box (N : ℕ) (p : ℕ → ℕ → Prop)
    (dn : ∀ ⦃i j k l⦄, i ≤ k → j ≤ l → p k l → p i j) : Shape := by
  classical
  refine ⟨(range N ×ˢ range N).filter fun x => p x.1 x.2, ?_⟩
  rintro ⟨k,l⟩ ⟨i,j⟩ h hkl
  obtain ⟨hi,hj⟩ := Prod.mk_le_mk.mp h
  simp only [coe_filter, Set.mem_setOf_eq, mem_product, mem_range] at hkl ⊢
  exact ⟨⟨lt_of_le_of_lt hi hkl.1.1,lt_of_le_of_lt hj hkl.1.2⟩,dn hi hj hkl.2⟩

lemma mem_box {N p dn i j} : (i,j) ∈ box N p dn ↔ (i < N ∧ j < N) ∧ p i j := by
  classical
  simp [box]

def stair (r : ℕ) : Shape :=
  box r (fun i j => i+j < r) (by intros; omega)

@[simp] lemma mem_stair {r i j : ℕ} : (i,j) ∈ stair r ↔ i+j < r := by
  rw [stair,mem_box]; omega

lemma cell_le_rank (X : Shape) (i j r : ℕ) (e : d X = r) (h : i+j < r) :
    (i,j) ∈ X := by
  by_contra g
  have h' := d_le_gap (X:=X) (u:=i) (v:=j) g
  omega

lemma stair_le_of_rank (X : Shape) (r : ℕ) (e : d X = r) : stair r ≤ X := by
  rintro ⟨i,j⟩ h
  exact cell_le_rank X i j r e (mem_stair.mp h)

lemma stair_le_of_d (X : Shape) : stair (d X) ≤ X := stair_le_of_rank X _ rfl

@[simp] lemma card_stair (r : ℕ) : (stair r).card = T r := by
  induction r with
  | zero =>
    have em : stair 0 = ⊥ := SetLike.ext (by rintro ⟨i,j⟩; simp)
    rw [em]; rfl
  | succ r ih =>
    let f : ℕ → Cell := fun i => (i,r-i)
    have dec : (stair (r+1)).cells = (stair r).cells ∪ (range (r+1)).image f := by
      ext ⟨i,j⟩
      simp only [mem_cells,mem_stair,mem_union,mem_image,mem_range,f,Prod.mk.injEq]
      constructor
      · intro h
        by_cases h' : i+j<r
        · exact Or.inl h'
        · exact Or.inr ⟨i,by omega,rfl,by omega⟩
      · rintro (h|⟨k,hk,h₁,h₂⟩) <;> omega
    have dj : Disjoint (stair r).cells ((range (r+1)).image f) := by
      apply disjoint_left.mpr
      intro x hx hy
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
      simp only [f,mem_cells,mem_stair] at hx
      omega
    have inj : Function.Injective f := fun _ _ h => congrArg Prod.fst h
    unfold YoungDiagram.card at *
    rw [dec,card_union_of_disjoint dj,card_image_of_injective _ inj,card_range,ih,T_succ]
    omega

lemma stair_le_iff {m n : ℕ} : stair m ≤ stair n ↔ m ≤ n := by
  constructor
  · intro h
    by_contra! g
    have hm : (n,0) ∈ stair m := mem_stair.mpr (by omega)
    have hn : (n,0) ∈ stair n := h hm
    simp at hn
  · intro h
    rintro ⟨i,j⟩ hp
    exact mem_stair.mpr (lt_of_lt_of_le (mem_stair.mp hp) h)

lemma stair_inj {m n : ℕ} : stair m = stair n → m = n :=
  fun h => le_antisymm (stair_le_iff.mp h.le) (stair_le_iff.mp h.ge)

lemma cost_le (X : Shape) : T (d X) ≤ X.card := by
  simpa only [card_stair] using card_mono (stair_le_of_d X)

lemma exists_gap {X : Shape} {r : ℕ} (h : X.card < T (r+1)) :
    ∃ u v : ℕ, u+v = r ∧ (u,v) ∉ X := by
  by_contra! bad
  have hs : stair (r+1) ≤ X := by
    rintro ⟨i,j⟩ hp
    have h' := mem_stair.mp (show (i,j) ∈ stair (r+1) from hp)
    exact X.up_left_mem (le_refl i) (show j ≤ r-i by omega) (bad i (r-i) (by omega))
  have := card_mono hs
  rw [card_stair] at this
  omega

/-- First or second set of two extension labels. -/
abbrev Twin := Shape × Shape

def wt (p : Twin) := p.1.card + p.2.card
def ht (p : Twin) := p.1.colLen 0 + p.2.colLen 0

lemma ht_le (p : Twin) : ht p ≤ wt p :=
  Nat.add_le_add (col_bound _ _) (col_bound _ _)

lemma wt_mono {x y : Twin} (h : x ≤ y) : wt x ≤ wt y :=
  Nat.add_le_add (card_mono h.1) (card_mono h.2)

lemma wt_rigid {x y : Twin} (h : x ≤ y) (e : wt y ≤ wt x) : x = y := by
  have a := card_mono h.1
  have b := card_mono h.2
  unfold wt at e
  exact Prod.ext (eq_by_card h.1 (by omega)) (eq_by_card h.2 (by omega))

lemma wt_sup_gt {x y : Twin} (e : wt x = wt y) (ne : x ≠ y) :
    wt x < wt (x ⊔ y) := by
  by_contra! g
  exact ne ((wt_rigid (le_sup_left (b:=y)) g).trans
    (wt_rigid (le_sup_right (a:=x)) (e ▸ g : wt (x ⊔ y) ≤ wt y)).symm)

def Fill (r : ℕ) (p : Twin) (i j : ℕ) : Prop :=
  i+j<r ∨ (i,i+j-r) ∈ p.1 ∨ (j,i+j-r) ∈ p.2

lemma fill_down (r : ℕ) (p : Twin) :
    ∀ ⦃i j k l⦄, i ≤ k → j ≤ l → Fill r p k l → Fill r p i j := by
  intro i j k l hi hj h
  rcases h with h|h|h
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inl (p.1.up_left_mem hi (by omega) h))
  · exact Or.inr (Or.inr (p.2.up_left_mem hj (by omega) h))

def build (r : ℕ) (p : Twin) : Shape :=
  box (r+wt p) (Fill r p) (fill_down r p)

lemma mem_build {r i j : ℕ} {p : Twin} :
    (i,j) ∈ build r p ↔ i+j<r ∨ (i,i+j-r) ∈ p.1 ∨ (j,i+j-r) ∈ p.2 := by
  rw [build,mem_box]
  refine ⟨fun h => h.2,fun h => ⟨?_,h⟩⟩
  unfold wt
  rcases h with h|h|h
  · omega
  · have := mem_bound h; omega
  · have := mem_bound h; omega

lemma build_trans (r : ℕ) (p : Twin) : (build r p).transpose = build r p.swap := by
  apply SetLike.ext
  rintro ⟨i,j⟩
  simp only [mem_transpose,Prod.swap_prod_mk,mem_build,Prod.fst_swap,Prod.snd_swap]
  rw [add_comm j i,or_comm (a:=(_,_) ∈ p.1)]

lemma build_sup (r : ℕ) (p q : Twin) :
    build r p ⊔ build r q = build r (p ⊔ q) := by
  apply SetLike.ext
  rintro ⟨i,j⟩
  simp only [mem_sup,mem_build,Prod.fst_sup,Prod.snd_sup]
  tauto

lemma stair_le_build (r : ℕ) (p : Twin) : stair r ≤ build r p := by
  rintro ⟨i,j⟩ hp
  exact mem_build.mpr (Or.inl (mem_stair.mp hp))

lemma gap_ht {r u v : ℕ} {p : Twin} (e : u+v = r) :
    (u,v) ∉ build r p ↔ p.1.colLen 0 ≤ u ∧ p.2.colLen 0 ≤ v := by
  rw [mem_build,e,Nat.sub_self,mem_iff_lt_colLen,mem_iff_lt_colLen]
  omega

lemma overflow {r : ℕ} {p : Twin} (h : r < ht p) : stair (r+1) ≤ build r p := by
  rintro ⟨i,j⟩ hp
  have hp' := mem_stair.mp (show (i,j) ∈ stair (r+1) from hp)
  by_cases g : i+j < r
  · exact mem_build.mpr (Or.inl g)
  · by_contra hx
    have := (gap_ht (p:=p) (u:=i) (v:=j) (r:=r) (by omega)).mp hx
    unfold ht at h
    omega

/-- Shifts into rows and columns. -/
def shift (r : ℕ) (p : Cell) : Cell := (p.1,r+p.2-p.1)
def east (r : ℕ) (A : Shape) := A.cells.image (shift r)
def south (r : ℕ) (B : Shape) := (east r B).image Prod.swap

lemma in_east {r i j : ℕ} {A : Shape} (h : A.colLen 0 ≤ r+1) :
    (i,j) ∈ east r A ↔ r ≤ i+j ∧ (i,i+j-r) ∈ A := by
  constructor
  · intro x
    obtain ⟨⟨k,l⟩,hp,g⟩ := mem_image.mp x
    simp only [shift,Prod.mk.injEq] at g
    have hh := col0 A (i:=k) (j:=l) hp
    obtain ⟨rfl,rfl⟩ := g
    rw [show k + (r+l-k) - r = l by omega]
    exact ⟨by omega,hp⟩
  · rintro ⟨hh,hp⟩
    refine mem_image.mpr ⟨(i,i+j-r),hp,?_⟩
    simp only [shift,Prod.mk.injEq]
    exact ⟨trivial,by omega⟩

lemma in_south {r i j : ℕ} {B : Shape} (h : B.colLen 0 ≤ r+1) :
    (i,j) ∈ south r B ↔ r ≤ i+j ∧ (j,i+j-r) ∈ B := by
  have hs : (i,j) ∈ south r B ↔ (j,i) ∈ east r B := by
    constructor
    · intro hx
      obtain ⟨x,hx,e⟩ := mem_image.mp hx
      have : x = (j,i) := Prod.swap_injective e
      exact this ▸ hx
    · exact fun hx => mem_image.mpr ⟨(j,i),hx,rfl⟩
  rw [hs,in_east h,add_comm j i]

lemma card_east {r : ℕ} {A : Shape} (h : A.colLen 0 ≤ r+1) :
    (east r A).card = A.card := by
  refine card_image_of_injOn ?_
  rintro ⟨i,j⟩ hx ⟨k,l⟩ hy he
  have h₁ := col0 A (i:=i) (j:=j) hx
  have h₂ := col0 A (i:=k) (j:=l) hy
  simp only [shift,Prod.mk.injEq] at he
  exact Prod.ext he.1 (show j=l by omega)

/-- The labels still count cells exactly with a total height of r+1. -/
lemma card_build {r : ℕ} {p : Twin} (h : ht p ≤ r+1) :
    (build r p).card = T r + wt p := by
  unfold ht at h
  have h₁ : p.1.colLen 0 ≤ r+1 := by omega
  have h₂ : p.2.colLen 0 ≤ r+1 := by omega
  have decomp : (build r p).cells = (stair r).cells ∪ (east r p.1 ∪ south r p.2) := by
    ext ⟨i,j⟩
    simp only [mem_cells,mem_build,mem_union,mem_stair,in_east h₁,in_south h₂]
    rcases lt_or_ge (i+j) r with hb|hb
    · simp [hb]
    · simp [hb]
  have hj : Disjoint (east r p.1) (south r p.2) := by
    apply disjoint_left.mpr
    rintro ⟨i,j⟩ hu hv
    obtain ⟨hi,hu⟩ := (in_east h₁).mp hu
    have hv := ((in_south h₂).mp hv).2
    have := col0 p.1 hu
    have := col0 p.2 hv
    omega
  have hk : Disjoint (stair r).cells (east r p.1 ∪ south r p.2) := by
    apply disjoint_left.mpr
    rintro ⟨i,j⟩ hx hy
    have ha := mem_stair.mp (show (i,j) ∈ stair r from hx)
    rcases mem_union.mp hy with h'|h'
    · exact (not_lt.mpr ((in_east h₁).mp h').1) ha
    · exact (not_lt.mpr ((in_south h₂).mp h').1) ha
  change (build r p).cells.card = _
  rw [decomp,card_union_of_disjoint hk,card_union_of_disjoint hj,card_east h₁,
      south,card_image_of_injective _ Prod.swap_injective,card_east h₂]
  rw [← card_stair r]
  rfl

end
end Staircase
