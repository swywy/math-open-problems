import Growth.Width

/-! Unbounded excess at each prescribed prime, in the notation of
Chan-Liang Chung, arXiv:2612.11603v1, pp. 2, 3, 8 and 11.
No explicit binary certificate is imported. -/
namespace Growth
open Chung (MaxPower indices G δ)

/-- The lower bound holds for every representation of the maximum prime power.
Existence of this maximum, a nonempty band and positivity of its gcd are explicit. -/
def Witness (q T n : ℕ) : Prop :=
  2 < n ∧ q < n ∧ Even n ∧ ¬ IsPrimePow n ∧ (∀ r : ℕ, n ≠ 2^r+2) ∧
  q ∣ n ∧ ¬ q^2 ∣ n ∧ n.factorization q = 1 ∧
  (∀ k : ℕ, 1 < k → k+1 < n → n.Coprime k → T+2 ≤ (n.choose k).factorization q) ∧
  (∃ P p e, MaxPower n P p e) ∧
  ∀ P p e, MaxPower n P p e →
    (indices n P).Nonempty ∧ 0 < G n P ∧ q^(T+2) ∣ G n P ∧
      (n*p).factorization q + T ≤ (G n P).factorization q ∧ G n P ≠ n*p ∧
      T ≤ δ n P p q ∧ (T : ℤ) ≤ excess n P p q ∧
      FirstWidth n (n-P) ∧ n*p ∣ G n P

/-- One prime q and one target T are fixed *before* the row n is chosen. -/
theorem unbounded (q : ℕ) (hq : q.Prime) (T : ℕ) (hT : 0 < T) (B : ℕ) :
    ∃ n : ℕ, B < n ∧ Witness q T n := by
  obtain ⟨es,hne,hg,hB,h2,h7,hcov⟩ := build_row hq hT (B+q)
  let n := row q (q^T) es
  have hq2 := hq.two_le
  have hqn : q < n := by unfold n; omega
  have hn : 2 < n := by omega
  have hnp := not_prime_power h2 h7
  have hval := exact_valuation hq hg
  have hd := row_dvd q hT es
  have h1 : n.factorization q = 1 := by
    have hn' : n ≠ 0 := by omega
    have hlo : 1 ≤ n.factorization q := (hq.pow_dvd_iff_le_factorization hn').mp
      (by rw [pow_one]; exact hd)
    have hhi : ¬ 2 ≤ n.factorization q := mt (hq.pow_dvd_iff_le_factorization hn').mpr hval
    omega
  have hi := interior_of_cover hq hT hg hcov
  refine ⟨n,by unfold n; omega,hn,hqn,even_iff_two_dvd.mpr h2,hnp,not_special h7,
    hd,hval,h1,hi,Chung.exists_maxPower n hn.le,?_⟩
  intro P p e hm
  have hlt : P < n := by
    refine lt_of_le_of_ne hm.2.2.2.1 fun h => hnp ?_
    exact (isPrimePow_nat_iff _).mpr ⟨p,e,hm.1,hm.2.1,hm.2.2.1.trans h⟩
  obtain ⟨hband,hpos,hdg,hgap,hneq,hδ,hint⟩ :=
    transfer hq hT hn h2 hnp hval hm (max_lower hq hg hne hm) hi
  exact ⟨hband,hpos,hdg,hgap,hneq,hδ,hint,first_width hm (tight hq hT hg hne hm),
    baseline_dvd hm hlt⟩

theorem infinitely_many (q : ℕ) (hq : q.Prime) (T : ℕ) (hT : 0 < T) :
    {n : ℕ | Witness q T n}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨n,hb,hw⟩ := unbounded q hq T hT B
  exact ⟨n,hw,hb⟩

/-- A direct statement with no custom witness predicate or truncated subtraction. -/
theorem unbounded_excess (q : ℕ) (hq : q.Prime) (T : ℕ) (hT : 0 < T) (B : ℕ) :
    ∃ n : ℕ, B < n ∧ 2 < n ∧ Even n ∧ ¬ IsPrimePow n ∧
      (∀ r : ℕ, n ≠ 2^r+2) ∧ q ∣ n ∧ ¬ q^2 ∣ n ∧
      (∃ P p e, MaxPower n P p e) ∧
      ∀ P p e, MaxPower n P p e → (indices n P).Nonempty ∧ 0 < G n P ∧
        G n P ≠ n*p ∧ (T : ℤ) ≤ ((G n P).factorization q : ℤ) -
          ((n*p).factorization q : ℤ) := by
  obtain ⟨n,hB,hn,_,h2,hnp,hsp,hd,hv,_,_,hex,hall⟩ := unbounded q hq T hT B
  refine ⟨n,hB,hn,h2,hnp,hsp,hd,hv,hex,?_⟩
  intro P p e hm
  obtain ⟨hne,hpos,_,_,hneq,_,hgt,_,_⟩ := hall P p e hm
  exact ⟨hne,hpos,hneq,hgt⟩

/-- A second direct statement, using the least cutoff from p. 2. All
problem-specific predicates in the statement are expanded into primitives.
The minimum concerns all entries. The final gcd uses only coprime indices. -/
theorem original (q : ℕ) (hq : Nat.Prime q) (T : ℕ) (hT : 0 < T) (B : ℕ) :
    ∃ n : ℕ, B < n ∧ 2 < n ∧ q < n ∧ Even n ∧ ¬ IsPrimePow n ∧
      (∀ r : ℕ, n ≠ 2^r+2) ∧ q ∣ n ∧ ¬ q^2 ∣ n ∧
      (∀ k : ℕ, 1 < k → k+1 < n → Nat.gcd n k = 1 →
        T+2 ≤ (Nat.choose n k).factorization q) ∧
      (∃ P p e : ℕ, Nat.Prime p ∧ 0 < e ∧ p^e = P ∧ P ≤ n ∧
        ∀ R : ℕ, IsPrimePow R → R ≤ n → R ≤ P) ∧
      ∀ P p e : ℕ,
        (Nat.Prime p ∧ 0 < e ∧ p^e = P ∧ P ≤ n ∧
          ∀ R : ℕ, IsPrimePow R → R ≤ n → R ≤ P) →
        let common := fun b : ℕ =>
          ∃ d : ℕ, 1 < d ∧ ∀ k : ℕ, b < k → k < n-b → d ∣ Nat.choose n k
        ∃ b : ℕ, common b ∧ (∀ a : ℕ, a < b → ¬ common a) ∧ b = n-P ∧
          let I := (Finset.range (n-b)).filter (fun k => b < k ∧ Nat.gcd n k = 1)
          let g := (I.image (Nat.choose n)).gcd id
          I.Nonempty ∧ 0 < g ∧ n*p ∣ g ∧ g ≠ n*p ∧
            (T : ℤ) ≤ (g.factorization q : ℤ) - ((n*p).factorization q : ℤ) := by
  obtain ⟨n,hB,hn,hq',h2,hnp,hsp,hd,hv,_,hi,hex,hall⟩ := unbounded q hq T hT B
  refine ⟨n,hB,hn,hq',h2,hnp,hsp,hd,hv,hi,hex,?_⟩
  intro P p e hm
  obtain ⟨hne,hpos,_,_,hneq,_,hgt,hmin,hbase⟩ := hall P p e hm
  refine ⟨n-P,hmin.1,hmin.2,rfl,?_⟩
  have hP := hm.2.2.2.1
  rw [show n-(n-P) = P by omega]
  exact ⟨hne,hpos,hbase,hneq,hgt⟩

end Growth

#print axioms Growth.unbounded
#print axioms Growth.infinitely_many
#print axioms Growth.unbounded_excess
#print axioms Growth.original
