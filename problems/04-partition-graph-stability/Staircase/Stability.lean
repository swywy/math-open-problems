import Staircase.Classification

/-! The two isomorphism assertions of Conjecture 6.1. -/
namespace Staircase
noncomputable section

lemma iso_chain {f : ℕ → ℕ} {A : ℕ}
    (step : ∀ i, A ≤ i → Nonempty ((H (f i)).Iso (H (f (i+1))))) :
    ∀ k l, A ≤ k → A ≤ l → Nonempty ((H (f k)).Iso (H (f l))) := by
  have reach : ∀ i, A ≤ i → Nonempty ((H (f A)).Iso (H (f i))) := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => exact ⟨SimpleGraph.Iso.refl⟩
    | succ i hi ih =>
      obtain ⟨x⟩ := ih
      obtain ⟨y⟩ := step i hi
      exact ⟨RelIso.trans x y⟩
  intro k l hk hl
  obtain ⟨x⟩ := reach k hk
  obtain ⟨y⟩ := reach l hl
  exact ⟨RelIso.trans (RelIso.symm x) y⟩

/-- Any two indices in the square stable range, without a finite cutoff. -/
theorem square_stability (h k l : ℕ) (hk : h+2 ≤ k) (hl : h+2 ≤ l) :
    Nonempty ((H (k^2+h)).Iso (H (l^2+h))) := by
  refine iso_chain (f:=fun i => square i h) ?_ k l hk hl
  intro i hi
  obtain ⟨j,hj,rfl⟩ : ∃ j, h ≤ j ∧ i = j+2 := ⟨i-2,by omega,by omega⟩
  have none : ∀ m n, ¬Top (square (j+2) h) m n := by
    rw [← next_square hj]; exact noTop_next _
  have a := shiftIso _ none
  rw [next_square (Nat.le_succ_of_le hj)] at a
  exact ⟨a⟩

/-- Any two indices in the product stable range, without a finite cutoff. -/
theorem product_stability (h k l : ℕ) (hk : h+1 ≤ k) (hl : h+1 ≤ l) :
    Nonempty ((H (k*(k+1)+h)).Iso (H (l*(l+1)+h))) := by
  refine iso_chain (f:=fun i => product i h) ?_ k l hk hl
  intro i hi
  obtain ⟨j,hj,rfl⟩ : ∃ j, h ≤ j ∧ i = j+1 := ⟨i-1,by omega,by omega⟩
  have none : ∀ m n, ¬Top (product (j+1) h) m n := by
    rw [← next_product hj]; exact noTop_next _
  have a := shiftIso _ none
  rw [next_product (Nat.le_succ_of_le hj)] at a
  exact ⟨a⟩

end
end Staircase
