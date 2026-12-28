import Staircase.Assembly

/-! Full two-ended parametrization, proved directly on Ferrers shapes.
A gap on the first outside diagonal gives a cut. -/
namespace Staircase
open YoungDiagram
noncomputable section

lemma build_drop {r u v : ℕ} {p : Twin} (e : u+v=r) (hv : p.2.colLen 0 ≤ v)
    {i : ℕ} (hi : i < u) :
    (build r p).rowLen (i+1) < (build r p).rowLen i := by
  let j := (build r p).rowLen (i+1)
  apply mem_iff_lt_rowLen.mp
  change (i,j) ∈ build r p
  by_cases h : i+j < r
  · exact mem_build.mpr (Or.inl h)
  have hj : 0 < j := by omega
  have hm : (i+1,j-1) ∈ build r p := mem_iff_lt_rowLen.mpr (show j-1 < j by omega)
  rcases mem_build.mp hm with h'|h'|h'
  · omega
  · exact mem_build.mpr <| Or.inr <| Or.inl <|
      p.1.up_left_mem (by omega) (by omega) h'
  · have := col0 p.2 h'
    omega

lemma d_build {r : ℕ} {p : Twin} (h : ht p ≤ r) : d (build r p) = r := by
  unfold ht at h
  let u := p.1.colLen 0
  let v := r-u
  have e : u+v = r := by unfold u v; omega
  have hu : p.1.colLen 0 ≤ u := le_rfl
  have hv : p.2.colLen 0 ≤ v := by unfold v u; omega
  apply Eq.trans _ e
  refine d_of_cut ((gap_ht e).mpr ⟨hu,hv⟩) (fun _ hi => build_drop e hv hi) ?_
  intro j hj
  have c := build_drop (p:=p.swap) (i:=j) (show v+u=r by omega) hu hj
  rw [← build_trans, rowLen_transpose, rowLen_transpose] at c
  exact ⟨c, mem_iff_lt_colLen.mp (mem_build.mpr (Or.inl (by omega)))⟩

lemma build_rigid {r : ℕ} {p q : Twin} (h : (build r p).card < T (r+1))
    (e : build r p = build r q) : p=q := by
  have he : build r (p ⊔ q) = build r p := by rw [← build_sup,← e,sup_idem]
  have height : ∀ x, build r x = build r p → ht x ≤ r := by
    intro x hx
    by_contra! g
    have := card_mono (overflow g)
    rw [hx,card_stair] at this
    omega
  have h₁ := card_build (Nat.le_succ_of_le (height p rfl))
  have h₂ := card_build (Nat.le_succ_of_le (height q e.symm))
  have h₃ := card_build (Nat.le_succ_of_le (height _ he))
  rw [he] at h₃
  rw [← e] at h₂
  exact (wt_rigid (le_sup_left (a:=p) (b:=q)) (by omega)).trans
    (wt_rigid (le_sup_right (a:=p) (b:=q)) (by omega)).symm

lemma slope {X : Shape} {u : ℕ}
    (h : ∀ i < u, X.rowLen (i+1) < X.rowLen i)
    {i k : ℕ} (hi : i ≤ k) (hk : k ≤ u) :
    X.rowLen k + k ≤ X.rowLen i + i := by
  induction k, hi using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk' ih =>
    have := ih (by omega)
    have := h k (by omega)
    omega

/-- Read the cells protruding from the staircase above a gap. -/
def readTop (X : Shape) (r u : ℕ)
    (h : ∀ i < u, X.rowLen (i+1) < X.rowLen i) : Shape :=
  box (u+X.card) (fun i j => i<u ∧ r+j < X.rowLen i+i) (by
    intro i j k l hi hj hp
    have hs := slope h hi hp.1.le
    obtain ⟨h₁,h₂⟩ := hp
    exact ⟨by omega,by omega⟩)

lemma mem_readTop {X : Shape} {r u i j : ℕ} {h} (_hu : u ≤ r) :
    (i,j) ∈ readTop X r u h ↔ i<u ∧ r+j < X.rowLen i+i := by
  rw [readTop,mem_box]
  have := row_bound X i
  omega

lemma readTop_height {X : Shape} {r u : ℕ} {h} (hu : u ≤ r) :
    (readTop X r u h).colLen 0 ≤ u := by
  by_contra! g
  have hh := mem_iff_lt_colLen.mpr g
  exact (lt_irrefl u) ((mem_readTop hu).mp hh).1

lemma build_surjective {X : Shape} {r : ℕ} (e : d X=r) (h : X.card < T (r+1)) :
    ∃ p : Twin, ht p ≤ r ∧ build r p = X := by
  obtain ⟨u,v,he,g⟩ := exists_gap h
  have hu : u ≤ r := by omega
  have hv : v ≤ r := by omega
  have hr : ∀ i < u, X.rowLen (i+1) < X.rowLen i :=
    fun _ hi => row_drop g (e.trans he.symm) hi
  have hc : ∀ j < v, X.transpose.rowLen (j+1) < X.transpose.rowLen j := by
    intro j hj
    rw [rowLen_transpose,rowLen_transpose]
    exact col_drop g (e.trans he.symm) hj
  refine ⟨(readTop X r u hr, readTop X.transpose r v hc),?_,?_⟩
  · exact (Nat.add_le_add (readTop_height (h:=hr) hu) (readTop_height (h:=hc) hv)).trans he.le
  · apply SetLike.ext
    rintro ⟨i,j⟩
    simp only [mem_build,mem_readTop hu,mem_readTop hv,rowLen_transpose]
    by_cases hij : i+j < r
    · exact iff_of_true (Or.inl hij) (cell_le_rank X i j r e hij)
    have hk := rowcol X i j
    constructor
    · rintro (h'|⟨_,h'⟩|⟨_,h'⟩) <;> rw [mem_iff_lt_rowLen] <;> omega
    · intro hx
      have hl : i<u ∨ j<v := by
        by_contra! hn
        exact g (X.up_left_mem hn.1 hn.2 hx)
      rw [mem_iff_lt_rowLen] at hx
      omega

/-- Coordinates for a shape of small excess, including empty shapes. -/
lemma staircase_coordinates {X : Shape} {r : ℕ} (e : d X=r) (h : X.card < T (r+1)) :
    ∃! p : Twin, T r + wt p = X.card ∧ build r p = X := by
  obtain ⟨p,hp,ep⟩ := build_surjective e h
  refine ⟨p, ⟨?_, ep⟩, ?_⟩
  · rw [← card_build (Nat.le_succ_of_le hp), ep]
  · intro q hq
    exact build_rigid (r:=r) (by rw [hq.2]; exact h) (hq.2.trans ep.symm)

end
end Staircase
