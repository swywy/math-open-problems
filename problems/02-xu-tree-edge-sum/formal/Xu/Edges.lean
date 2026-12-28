import Xu.Rank
import Mathlib.Data.Nat.Dist
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# From unordered edges to two rows of positions

The statement uses Mathlib's unordered edge finset. The proof below
checks the orientation and counts each edge once.
-/
namespace Xu
open Finset SimpleGraph
noncomputable section
variable {V : Type*}

/-- Absolute difference on an unordered pair. -/
def edgeDiff (f : V → ℕ) : Sym2 V → ℕ :=
  Sym2.lift ⟨fun u v => Nat.dist (f u) (f v), fun _ _ => Nat.dist_comm _ _⟩

@[simp] lemma edgeDiff_mk (f : V → ℕ) (i j : V) :
    edgeDiff f s(i,j) = Nat.dist (f i) (f j) := rfl

variable [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S T : Finset V} {f : V → ℕ}

/-- The target assertion, using the triangular number on all vertices. -/
def Solved (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ f : V → ℕ, Set.BijOn f Set.univ (Set.Icc 1 (Fintype.card V)) ∧
    (∑ e ∈ G.edgeFinset, edgeDiff f e) = tri (Fintype.card V)

/-- Data needed for the nontrivial case. -/
structure Rows (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) : Prop where
  bp : G.IsBipartiteWith S T
  covers : ∀ i, i ∈ S ∨ i ∈ T
  pos : ∀ i, 0 < G.degree i
  edges : G.edgeFinset.card + 1 = Fintype.card V

lemma Rows.flip (h : Rows G S T) : Rows G T S :=
  ⟨h.bp.symm, fun i => (h.covers i).symm, h.pos, h.edges⟩

lemma Rows.disjoint (h : Rows G S T) : Disjoint S T :=
  disjoint_left.mpr fun _ hi hj => Set.disjoint_left.mp h.bp.disjoint hi hj

lemma Rows.card (h : Rows G S T) : S.card + T.card = Fintype.card V := by
  classical
  have he : S ∪ T = univ := eq_univ_of_forall fun i => mem_union.mpr (h.covers i)
  rw [← card_union_of_disjoint h.disjoint, he, card_univ]

lemma Rows.deg (h : Rows G S T) : (∑ i ∈ S, G.degree i) = G.edgeFinset.card :=
  isBipartiteWith_sum_degrees_eq_card_edges h.bp

def extra (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : ℕ := G.degree v - 1

lemma Rows.degree (h : Rows G S T) (i : V) : G.degree i = extra G i + 1 := by
  unfold extra
  have := h.pos i
  omega

lemma Rows.mass (h : Rows G S T) : Xu.mass S (extra G) + 1 = T.card := by
  have hd := h.deg
  have eq : (∑ i ∈ S, G.degree i) = Xu.mass S (extra G) + S.card := by
    simp only [h.degree, Xu.mass, sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id, mul_one]
  have := h.edges
  have := h.card
  omega

/-- The oriented copy of the edge finset with X-endpoint first. -/
def links (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) : Finset (V × V) :=
  (S ×ˢ T).filter fun z => G.Adj z.1 z.2

omit [Fintype V] in
lemma mem_links {z : V × V} :
    z ∈ links G S T ↔ (z.1 ∈ S ∧ z.2 ∈ T) ∧ G.Adj z.1 z.2 := by
  simp only [links, mem_filter, mem_product]

lemma Rows.edges_oriented (h : Rows G S T) (f : V → ℕ) :
    (∑ z ∈ links G S T, Nat.dist (f z.1) (f z.2)) =
      ∑ e ∈ G.edgeFinset, edgeDiff f e := by
  apply sum_bij (fun z _ => s(z.1,z.2))
  · intro z hz
    exact mem_edgeFinset.mpr ((G.mem_edgeSet).mpr (mem_links.mp hz).2)
  · intro z hz w hw he
    rcases Sym2.eq_iff.mp he with ⟨ha,hb⟩|⟨ha,hb⟩
    · exact Prod.ext ha hb
    · have hzt : z.1 ∈ T := ha.symm ▸ (mem_links.mp hw).1.2
      exact (disjoint_left.mp h.disjoint (mem_links.mp hz).1.1 hzt).elim
  · intro e
    induction e using Sym2.inductionOn with
    | _ i j =>
      intro he
      have adj := (G.mem_edgeSet).mp (mem_edgeFinset.mp he)
      rcases h.bp.mem_of_adj adj with h1|h2
      · exact ⟨(i,j),mem_links.mpr ⟨h1,adj⟩,rfl⟩
      · exact ⟨(j,i),mem_links.mpr ⟨h2.symm,adj.symm⟩,Sym2.eq_iff.mpr (.inr ⟨rfl,rfl⟩)⟩
  · exact fun _ _ => rfl

lemma Rows.left_sum (h : Rows G S T) (f : V → ℕ) :
    (∑ z ∈ links G S T, f z.1) = ∑ i ∈ S, f i * G.degree i := by
  rw [links,sum_filter,sum_product]
  apply sum_congr rfl
  intro i hi
  change (∑ j ∈ T, if G.Adj i j then f i else 0) = _
  rw [← sum_filter, ← isBipartiteWith_neighborFinset h.bp hi,
    sum_const,nsmul_eq_mul,Nat.cast_id,card_neighborFinset_eq_degree,mul_comm]

lemma Rows.right_sum (h : Rows G S T) (f : V → ℕ) :
    (∑ z ∈ links G S T, f z.2) = ∑ j ∈ T, f j * G.degree j := by
  rw [links,sum_filter,sum_product,sum_comm]
  apply sum_congr rfl
  intro j hj
  change (∑ i ∈ S, if G.Adj i j then f j else 0) = _
  rw [← sum_filter, ← isBipartiteWith_neighborFinset' h.bp hj,
    sum_const,nsmul_eq_mul,Nat.cast_id,card_neighborFinset_eq_degree,mul_comm]

/-- Absolute values differ from signed lengths by twice the inverted lengths. -/
lemma Rows.length_identity (h : Rows G S T) (f : V → ℕ) :
    (∑ e ∈ G.edgeFinset, edgeDiff f e) + (∑ i ∈ S, f i * G.degree i) =
      (∑ j ∈ T, f j * G.degree j) + 2*(∑ z ∈ links G S T, (f z.1 - f z.2)) := by
  rw [← h.edges_oriented, ← h.left_sum, ← h.right_sum, mul_sum,
    ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro z _
  unfold Nat.dist
  omega

end
end Xu
