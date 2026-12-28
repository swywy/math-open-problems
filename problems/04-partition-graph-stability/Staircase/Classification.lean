import Staircase.Vertices

/-! Classify all edges by the union of the two endpoints. -/
namespace Staircase
open YoungDiagram
noncomputable section
variable {q : ℕ}

def stairs (m n : ℕ) : Twin := (stair m, stair n)

@[simp] lemma wt_stairs (m n : ℕ) : wt (stairs m n) = T m + T n := by
  simp [wt,stairs]

lemma stairs_inj {m n i j : ℕ} (h : stairs m n = stairs i j) : m=i ∧ n=j :=
  ⟨stair_inj (congrArg Prod.fst h),stair_inj (congrArg Prod.snd h)⟩

namespace Label

/-- The reference graph is computed at fixed profile by taking unions of the four labels. -/
def Ref (x y : Label q) : Prop :=
  x.a = y.a ∧ x.b = y.b ∧
  wt (x.L ⊔ y.L) + wt (x.R ⊔ y.R) = wt x.L + wt x.R + 1

/-- The actual graph, in coordinates. -/
def Edge (x y : Label q) : Prop := wt (x.draw ⊔ y.draw) = q+1

lemma edge_iff (x y : Label q) : Edge x y ↔ (H q).Adj x.vertex y.vertex :=
  (diff_iff x.vertex y.vertex).symm

lemma ref_up (x y : Label q) : Ref x.up y.up ↔ Ref x y := by
  simp only [Ref,up,Nat.add_right_cancel_iff]

lemma same_sup {x y : Label q} (ha : x.a=y.a) (hb : x.b=y.b) :
    x.draw ⊔ y.draw =
      (build x.a (x.L ⊔ y.L),build x.b (x.R ⊔ y.R)) := by
  unfold draw
  rw [Prod.mk_sup_mk,← ha,← hb,build_sup,build_sup]

lemma same_formula {x y : Label q} (ha : x.a=y.a) (hb : x.b=y.b)
    (hl : ht (x.L ⊔ y.L) ≤ x.a+1) (hr : ht (x.R ⊔ y.R) ≤ x.b+1) :
    Edge x y ↔ Ref x y := by
  unfold Ref Edge
  rw [same_sup ha hb]
  change (build _ _).card + (build _ _).card = _ ↔ _
  rw [card_build hl,card_build hr]
  have e := x.area
  omega

lemma ref_edge {x y : Label q} (h : Ref x y) : Edge x y := by
  obtain ⟨ha,hb,hc⟩ := h
  have h₀ := x.bounds
  have := ht_le (x.L ⊔ y.L)
  have := ht_le (x.R ⊔ y.R)
  exact (same_formula ha hb (by omega) (by omega)).mpr ⟨ha,hb,hc⟩

lemma base_le (x : Label q) : stairs x.a x.b ≤ x.draw :=
  ⟨stair_le_build _ _,stair_le_build _ _⟩

/-- Any edge not already present in the reference graph completes a minimal
pair of staircases. This includes edges between different profiles. -/
theorem classify {x y : Label q} (h : Edge x y) (g : ¬Ref x y) :
    ∃ m n, Top q m n ∧ x.draw ⊔ y.draw = stairs m n := by
  have finish : ∀ m n, rho q < m+n → stairs m n ≤ x.draw ⊔ y.draw →
      ∃ m n, Top q m n ∧ x.draw ⊔ y.draw = stairs m n := by
    intro m n big below
    have w := wt_mono below
    rw [wt_stairs, show wt (x.draw ⊔ y.draw) = q+1 from h] at w
    have top := top_of_cost big w
    exact ⟨m,n,top,(wt_rigid below (by rw [wt_stairs,top.2]; exact le_of_eq h)).symm⟩
  have px := x.prof
  have py := y.prof
  rcases lt_trichotomy x.a y.a with ha|ha|ha
  · apply finish y.a x.b (by omega)
    exact ⟨le_trans y.base_le.1 le_sup_right,le_trans x.base_le.2 le_sup_left⟩
  · have hb : x.b = y.b := by omega
    by_cases hl : x.a < ht (x.L ⊔ y.L)
    · apply finish (x.a+1) x.b (by omega)
      rw [same_sup ha hb]
      exact ⟨overflow hl,stair_le_build _ _⟩
    by_cases hr : x.b < ht (x.R ⊔ y.R)
    · apply finish x.a (x.b+1) (by omega)
      rw [same_sup ha hb]
      exact ⟨stair_le_build _ _,overflow hr⟩
    exact False.elim (g ((same_formula ha hb (by omega) (by omega)).mp h))
  · apply finish x.a y.b (by omega)
    exact ⟨le_trans x.base_le.1 le_sup_left,le_trans y.base_le.2 le_sup_right⟩

lemma stable_iff (none : ∀ a b, ¬Top q a b) (x y : Label q) : Edge x y ↔ Ref x y := by
  refine ⟨fun h => ?_,ref_edge⟩
  by_contra g
  obtain ⟨m,n,ht,_⟩ := classify h g
  exact none m n ht

lemma next_iff (x y : Label q) : Edge x.up y.up ↔ Ref x y :=
  (stable_iff (noTop_next q) x.up y.up).trans (ref_up x y)

end Label

/-- The canonical step is a graph isomorphism at every non-terminal offset. -/
def shiftIso (q : ℕ) (none : ∀ a b, ¬Top q a b) : (H q).Iso (H (next q)) where
  toEquiv := (Label.equiv q).symm.trans ((Label.step q).trans (Label.equiv (next q)))
  map_rel_iff' := by
    intro u v
    obtain ⟨x,rfl⟩ := (Label.equiv q).surjective u
    obtain ⟨y,rfl⟩ := (Label.equiv q).surjective v
    simp only [Equiv.trans_apply,Equiv.symm_apply_apply]
    change (H (next q)).Adj x.up.vertex y.up.vertex ↔ (H q).Adj x.vertex y.vertex
    rw [← Label.edge_iff,← Label.edge_iff,Label.next_iff,Label.stable_iff none]

end
end Staircase
