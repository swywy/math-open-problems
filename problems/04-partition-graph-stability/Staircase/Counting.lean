import Staircase.Classification

/-! Count unordered graph edges by first counting ordered adjacent pairs.
For a fixed upper staircase pair, different orientations are kept distinct. -/
namespace Staircase
open YoungDiagram
noncomputable section
variable {q : ℕ}

def darts (q : ℕ) := {p : Label q × Label q | p.1.Edge p.2}
def baseline (q : ℕ) := {p : Label q × Label q | p.1.Ref p.2}
def extra (q : ℕ) := darts q \ baseline q

/-- The contribution of a single upper pair, indexed by the union of the drawings. -/
def block (q m n : ℕ) :=
  {p : Label q × Label q | p.1.draw ⊔ p.2.draw = stairs m n ∧ ¬p.1.Ref p.2}

lemma ncard_pull {α β : Type} (f : α ≃ β) (s : Set α) (t : Set β)
    (h : ∀ a, a ∈ s ↔ f a ∈ t) : s.ncard = t.ncard := by
  have eq : s = f ⁻¹' t := Set.ext h
  rw [eq]
  exact Set.ncard_preimage_of_injective_subset_range f.injective (by
    intro b _; exact f.surjective b)

lemma darts_card (q : ℕ) : (darts q).ncard = 2 * edges q := by
  classical
  letI : Fintype (V q) := Fintype.ofFinite _
  let S : Finset (V q × V q) :=
    Finset.univ.filter (fun p => (H q).Adj p.1 p.2)
  have e : (darts q).ncard = (S : Set (V q × V q)).ncard := by
    refine ncard_pull (Equiv.prodCongr (Label.equiv q) (Label.equiv q)) _ _ ?_
    rintro ⟨x,y⟩
    rw [Finset.mem_coe,Finset.mem_filter]
    simp only [Finset.mem_univ,true_and]
    exact Label.edge_iff _ _
  rw [e,Set.ncard_coe_finset]
  have hc : S.card = 2 * (H q).edgeFinset.card := by
    rw [SimpleGraph.two_mul_card_edgeFinset]
  rw [hc,SimpleGraph.edgeFinset_card,edges,Nat.card_eq_fintype_card]

lemma baseline_card (q : ℕ) : (baseline q).ncard = 2 * edges (next q) := by
  rw [← darts_card]
  refine ncard_pull (Equiv.prodCongr (Label.step q) (Label.step q)) _ _ ?_
  rintro ⟨x,y⟩
  exact (Label.next_iff x y).symm

/-- No subtraction in the proof, so no possible truncation loophole. -/
lemma edge_balance (q : ℕ) :
    (extra q).ncard + 2 * edges (next q) = 2 * edges q := by
  have sub : baseline q ⊆ darts q := fun _ h => Label.ref_edge h
  rw [← darts_card q,← baseline_card q]
  exact Set.ncard_diff_add_ncard_of_subset sub

lemma extra_union {x y : Label q} (h : (x,y) ∈ extra q) :
    ∃ m n, Top q m n ∧ (x,y) ∈ block q m n := by
  obtain ⟨m,n,t,e⟩ := Label.classify h.1 h.2
  exact ⟨m,n,t,e,h.2⟩

lemma block_sub {m n : ℕ} (t : Top q m n) : block q m n ⊆ extra q := by
  rintro ⟨x,y⟩ ⟨h,g⟩
  refine ⟨?_,g⟩
  change x.draw ⊔ y.draw = _ at h
  change wt (x.draw ⊔ y.draw) = q+1
  rw [h,wt_stairs,t.2]

lemma block_disjoint {m n i j : ℕ} (h : m ≠ i ∨ n ≠ j) :
    Disjoint (block q m n) (block q i j) := by
  apply Set.disjoint_left.mpr
  intro p hp hq
  have := stairs_inj (hp.1.symm.trans hq.1)
  exact h.elim (fun hh => hh this.1) (fun hh => hh this.2)

lemma square_extra (h : ℕ) :
    extra (square (h+1) h) = block (square (h+1) h) (h+1) (h+1) := by
  refine Set.Subset.antisymm ?_ (block_sub ((top_square_iff h _ _).mpr ⟨rfl,rfl⟩))
  rintro ⟨x,y⟩ he
  obtain ⟨m,n,t,hb⟩ := extra_union he
  obtain ⟨rfl,rfl⟩ := (top_square_iff h m n).mp t
  exact hb

lemma product_extra (h : ℕ) :
    extra (product h h) = block (product h h) (h+1) h ∪ block (product h h) h (h+1) := by
  refine Set.Subset.antisymm ?_ (Set.union_subset
    (block_sub ((top_product_iff h _ _).mpr (Or.inl ⟨rfl,rfl⟩)))
    (block_sub ((top_product_iff h _ _).mpr (Or.inr ⟨rfl,rfl⟩))))
  rintro ⟨x,y⟩ he
  obtain ⟨m,n,t,hb⟩ := extra_union he
  rcases (top_product_iff h m n).mp t with ⟨hm,hn⟩|⟨hm,hn⟩
  · subst m n; exact Or.inl hb
  · subst m n; exact Or.inr hb

end
end Staircase
