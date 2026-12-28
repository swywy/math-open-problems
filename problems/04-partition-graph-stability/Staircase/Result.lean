import Staircase.Stability
import Staircase.BlockCount

/-! Exact differences. The main theorem below restates the four assertions
of F. B. Lyudogovskiy, arXiv:2612.35794v1, page 6, Conjecture 6.1. -/
namespace Staircase
noncomputable section

lemma square_balance (h : ℕ) :
    edges ((h+1)^2+h) = edges ((h+2)^2+h) + (2*h^2+h+1) := by
  have b := edge_balance (square (h+1) h)
  rw [square_extra, next_square le_rfl] at b
  have t := (top_square_iff h _ _).mpr (And.intro rfl rfl)
  have c := Upper.block_card t
  change edges (square (h+1) h) = edges (square (h+2) h) + _
  nlinarith only [b,c]

lemma product_balance (h : ℕ) (hh : 1 ≤ h) :
    edges (h*(h+1)+h) + 2*h = edges ((h+1)*(h+2)+h) + (4*h^2+2) := by
  have b := edge_balance (product h h)
  rw [product_extra, next_product le_rfl,
      Set.ncard_union_eq (block_disjoint (Or.inl (by omega : h+1 ≠ h)))] at b
  have t₁ := (top_product_iff h _ _).mpr (Or.inl ⟨rfl,rfl⟩)
  have t₂ := (top_product_iff h _ _).mpr (Or.inr ⟨rfl,rfl⟩)
  change edges (product h h) + 2*h = edges (product (h+1) h) + _
  cases h with
  | zero => omega
  | succ i =>
    have c₁ := Upper.block_card t₁
    have c₂ := Upper.block_card t₂
    nlinarith only [b,c₁,c₂]

theorem square_difference (h : ℕ) :
    edges ((h+1)^2+h) - edges ((h+2)^2+h) = 2*h^2 + h + 1 := by
  have := square_balance h
  omega

theorem product_difference (h : ℕ) (hh : 1 ≤ h) :
    edges (h*(h+1)+h) - edges ((h+1)*(h+2)+h) = 4*h^2 - 2*h + 2 := by
  have := product_balance h hh
  have hle : 2*h ≤ 4*h^2 := by nlinarith
  omega

/-- The complete conjecture, including both exact thresholds and both endpoint formulas. -/
theorem conjecture_6_1 :
    (∀ h k l : ℕ, h+2 ≤ k → h+2 ≤ l → Nonempty ((H (k^2+h)).Iso (H (l^2+h)))) ∧
    (∀ h k l : ℕ, h+1 ≤ k → h+1 ≤ l →
        Nonempty ((H (k*(k+1)+h)).Iso (H (l*(l+1)+h)))) ∧
    (∀ h : ℕ, edges ((h+1)^2+h) - edges ((h+2)^2+h) = 2*h^2+h+1) ∧
    (∀ h : ℕ, 1 ≤ h →
        edges (h*(h+1)+h) - edges ((h+1)*(h+2)+h) = 4*h^2-2*h+2) :=
  ⟨square_stability,product_stability,square_difference,product_difference⟩

end
end Staircase
