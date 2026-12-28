import Growth

/-! A separate type-level audit of the statement. The goal mentions only
Lean and Mathlib primitives. The proof is a direct application, so the
kernel must identify the statement by definitional equality alone. -/
namespace Audit

theorem literal (q : ℕ) (hq : Nat.Prime q) (T : ℕ) (hT : 0 < T) (B : ℕ) :
    ∃ n : ℕ, B < n ∧ 2 < n ∧ Even n ∧ ¬ IsPrimePow n ∧
      (∀ r : ℕ, n ≠ 2^r+2) ∧ q ∣ n ∧ ¬ q^2 ∣ n ∧
      (∃ P p e : ℕ, Nat.Prime p ∧ 0 < e ∧ p^e = P ∧ P ≤ n ∧
        ∀ R : ℕ, IsPrimePow R → R ≤ n → R ≤ P) ∧
      ∀ P p e : ℕ,
        (Nat.Prime p ∧ 0 < e ∧ p^e = P ∧ P ≤ n ∧
          ∀ R : ℕ, IsPrimePow R → R ≤ n → R ≤ P) →
        let indices := (Finset.range P).filter (fun k => n-P < k ∧ Nat.gcd n k = 1)
        let g := (indices.image (Nat.choose n)).gcd id
        indices.Nonempty ∧ 0 < g ∧ g ≠ n*p ∧
          (T : ℤ) ≤ (g.factorization q : ℤ) - ((n*p).factorization q : ℤ) :=
  Growth.unbounded_excess q hq T hT B

end Audit
#print Audit.literal
#print axioms Audit.literal
