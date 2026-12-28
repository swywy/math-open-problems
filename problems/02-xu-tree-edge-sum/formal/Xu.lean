import Xu.Moves

/-!
# Meiping Xu's sum-existence question

Source: Mathematics **14** (2026), 4367, §7, p.14,
<https://doi.org/10.3390/math14234367>.
The theorem concerns one sum of edge lengths. Repeated lengths are allowed.
-/
namespace Xu
open Finset SimpleGraph
noncomputable section
variable {V : Type*} [Fintype V] {G : SimpleGraph V}

lemma tree_rows [DecidableRel G.Adj] [Nontrivial V] (ht : G.IsTree) :
    ∃ S T : Finset V, Rows G S T := by
  classical
  obtain ⟨s,t,bp⟩ := ht.isBipartite.exists_isBipartiteWith
  have pc := ht.isConnected.preconnected
  refine ⟨s.toFinset,t.toFinset,?_,?_,fun v => pc.degree_pos_of_nontrivial v,ht.card_edgeFinset⟩
  · simpa using bp
  · intro i
    have mem : i ∈ G.support := by rw [pc.support_eq_univ]; exact Set.mem_univ _
    simpa using isBipartiteWith_support_subset bp mem

lemma solved_tree [DecidableRel G.Adj] (ht : G.IsTree) : Solved G := by
  by_cases h : 1 < Fintype.card V
  · letI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp h
    obtain ⟨S,T,rows⟩ := tree_rows ht
    exact rows.solve
  have he := ht.card_edgeFinset
  have hn : Fintype.card V=1 := by omega
  have emp : G.edgeFinset = ∅ := card_eq_zero.mp (by omega)
  refine ⟨fun _ => 1,onto_of_bounds _ (fun _ => by simp [hn]) ?_,?_⟩
  · exact fun i j _ => Fintype.card_le_one_iff.mp hn.le i j
  · simp [emp,hn,tri]

lemma tri_eq (n : ℕ) : tri n = n*(n-1)/2 :=
  (Nat.div_eq_of_eq_mul_right (by decide : 0<2) (tri_twice n).symm).symm

open scoped Classical in
/-- Every finite tree admits a bijection onto 1,...,n with total
absolute edge difference n(n-1)/2. No additional graph or size hypotheses. -/
theorem sum_existence (G : SimpleGraph V) (ht : G.IsTree) :
    ∃ σ : V → ℕ, Set.BijOn σ Set.univ (Set.Icc 1 (Fintype.card V)) ∧
      (∑ e ∈ G.edgeFinset, edgeDiff σ e) =
        Fintype.card V * (Fintype.card V - 1) / 2 := by
  rw [← tri_eq]
  exact solved_tree ht

end
end Xu
