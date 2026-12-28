import Xu.Edges

/-!
# A block exchange

From X then Y, move the first l vertices of Y before the last k
vertices of X, preserving the two internal orders.
-/
namespace Xu
open Finset SimpleGraph
noncomputable section
variable {V : Type*} {S T : Finset V} {p q f : V → ℕ} {N k l : ℕ}

def lower (N k l a : ℕ) := a+1 + if N ≤ a+k then l else 0
def upper (N k l b : ℕ) := N+1+b - if b<l then k else 0

lemma lower_inj {a b : ℕ} (e : lower N k l a = lower N k l b) : a=b := by
  unfold lower at e
  split_ifs at e <;> omega

lemma upper_inj {a b : ℕ} (hk : k ≤ N) (e : upper N k l a = upper N k l b) : a=b := by
  unfold upper at e
  split_ifs at e <;> omega

lemma lower_ne_upper {a b : ℕ} (ha : a < N) (hk : k ≤ N) :
    lower N k l a ≠ upper N k l b := by
  unfold lower upper
  split_ifs <;> omega

lemma crossing {a b : ℕ} (ha : a < N) (hk : k ≤ N)
    (h : upper N k l b < lower N k l a) : N ≤ a+k ∧ b < l := by
  unfold lower upper at h
  split_ifs at h <;> omega

variable [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

lemma onto_of_bounds (f : V → ℕ)
    (h : ∀ i, 1 ≤ f i ∧ f i ≤ Fintype.card V) (hi : Function.Injective f) :
    Set.BijOn f Set.univ (Set.Icc 1 (Fintype.card V)) := by
  have e : univ.image f = Icc 1 (Fintype.card V) := by
    apply eq_of_subset_of_card_le
    · intro a ha
      obtain ⟨i,_,rfl⟩ := mem_image.mp ha
      exact mem_Icc.mpr (h i)
    · rw [Nat.card_Icc,card_image_of_injective _ hi,card_univ]
      omega
  refine ⟨fun i _ => h i,hi.injOn,?_⟩
  intro a ha
  have he : a ∈ univ.image f := e.symm ▸ mem_Icc.mpr (Set.mem_Icc.mp ha)
  obtain ⟨i,_,ei⟩ := mem_image.mp he
  exact ⟨i,Set.mem_univ _,ei⟩

lemma Rows.swap_labels (h : Rows G S T)
    (hp : Places S p S.card) (hq : Places T q T.card)
    (hk : k ≤ S.card) (hl : l ≤ T.card) :
    ∃ f : V → ℕ, Set.BijOn f Set.univ (Set.Icc 1 (Fintype.card V)) ∧
      (∀ i ∈ S, f i = lower S.card k l (p i)) ∧
      (∀ j ∈ T, f j = upper S.card k l (q j)) := by
  classical
  let f (i : V) := if i ∈ S then lower S.card k l (p i) else upper S.card k l (q i)
  have a (i : V) (hi : i ∈ S) : f i = lower S.card k l (p i) := if_pos hi
  have b (i : V) (hi : i ∈ T) : f i = upper S.card k l (q i) :=
    if_neg fun e => disjoint_left.mp h.disjoint e hi
  have ne (i : V) (hi : i ∈ S) (j : V) (hj : j ∈ T) : f i ≠ f j := by
    rw [a i hi,b j hj]
    exact lower_ne_upper (hp.lt i hi) hk
  refine ⟨f,onto_of_bounds f ?_ ?_, a,b⟩
  · intro i
    rw [← h.card]
    rcases h.covers i with hs|ht
    · rw [a i hs,lower]
      have := hp.lt i hs
      split <;> omega
    · rw [b i ht,upper]
      have := hq.lt i ht
      split <;> omega
  · intro i j e
    rcases h.covers i with hi|hi <;> rcases h.covers j with hj|hj
    · rw [a i hi,a j hj] at e
      exact hp.inj hi hj (lower_inj e)
    · exact (ne i hi j hj e).elim
    · exact (ne j hj i hi e.symm).elim
    · rw [b i hi,b j hj] at e
      exact hq.inj hi hj (upper_inj hk e)

def tailDeg (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (p : V → ℕ) (k : ℕ) := ∑ i ∈ S with S.card ≤ p i+k, G.degree i

def headDeg (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V)
    (q : V → ℕ) (l : ℕ) := ∑ j ∈ T with q j<l, G.degree j

def inverted (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V)
    (p q : V → ℕ) (k l : ℕ) :=
  ∑ z ∈ links G S T, (lower S.card k l (p z.1) - upper S.card k l (q z.2))

lemma Rows.pos_sum (h : Rows G S T) (hp : Places S p S.card) :
    (∑ i ∈ S, p i * G.degree i) = tri S.card + mom S (extra G) p := by
  rw [← hp.sum,mom,← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  rw [h.degree]
  ring

lemma Rows.lower_sum (h : Rows G S T) (hp : Places S p S.card)
    (hf : ∀ i ∈ S, f i = lower S.card k l (p i)) :
    (∑ i ∈ S, f i * G.degree i) =
      tri S.card + mom S (extra G) p + G.edgeFinset.card + l * tailDeg G S p k := by
  rw [← h.pos_sum hp,← h.deg,tailDeg,mul_sum,sum_filter,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  rw [hf i hi, lower]
  split <;> ring

lemma Rows.upper_sum (h : Rows G S T) (hq : Places T q T.card) (hk : k ≤ S.card)
    (hf : ∀ j ∈ T, f j = upper S.card k l (q j)) :
    (∑ j ∈ T, f j * G.degree j) + k * headDeg G T q l =
      tri T.card + mom T (extra G) q + (S.card+1)*G.edgeFinset.card := by
  rw [← h.flip.pos_sum hq,← h.flip.deg,headDeg,mul_sum,mul_sum,sum_filter,
    ← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  rw [hf j hj, upper]
  split
  · rw [← add_mul,Nat.sub_add_cancel (by omega)]
    ring
  · simp only [Nat.sub_zero,add_zero]; ring

lemma rows_tri {a b n m : ℕ} (h : a+b=n) (hm : m+1=n) :
    tri n + tri a = tri b + a*m := by
  have e := tri_poly n
  rw [← h] at e ⊢
  nlinarith [tri_poly a,tri_poly b,congrArg (a*·) (h.trans hm.symm)]

/-- Exact arithmetic test for a block exchange. -/
theorem Rows.by_exchange (h : Rows G S T)
    (hp : Places S p S.card) (hq : Places T q T.card)
    (hk : k ≤ S.card) (hl : l ≤ T.card)
    (ok : mom T (extra G) q + 2 * inverted G S T p q k l =
      mom S (extra G) p + l * tailDeg G S p k + k * headDeg G T q l) :
    Solved G := by
  obtain ⟨f,hf,low,up⟩ := h.swap_labels hp hq hk hl
  have hi : (∑ z ∈ links G S T, (f z.1 - f z.2)) = inverted G S T p q k l := by
    apply sum_congr rfl
    intro z hz
    obtain ⟨⟨his,hjt⟩,_⟩ := mem_links.mp hz
    rw [low _ his,up _ hjt]
  have e := h.length_identity f
  rw [hi,h.lower_sum hp low] at e
  have eu := h.upper_sum hq hk up
  rw [add_mul,one_mul] at eu
  have et := rows_tri h.card h.edges
  exact ⟨f,hf,by omega⟩

omit [Fintype V] in
lemma no_inversion (hp : Places S p S.card) (hk : k ≤ S.card)
    (h : ∀ i ∈ S, ∀ j ∈ T, G.Adj i j → S.card ≤ p i+k → q j<l → False) :
    inverted G S T p q k l = 0 := by
  apply sum_eq_zero
  intro z hz
  obtain ⟨⟨his,hjt⟩,ha⟩ := mem_links.mp hz
  apply Nat.sub_eq_zero_of_le
  by_contra! e
  obtain ⟨a,b⟩ := crossing (hp.lt _ his) hk e
  exact h _ his _ hjt ha a b

lemma Rows.by_equal (h : Rows G S T)
    (hp : Places S p S.card) (hq : Places T q T.card)
    (eq : mom S (extra G) p = mom T (extra G) q) : Solved G := by
  apply h.by_exchange hp hq (Nat.zero_le _) (Nat.zero_le _)
  rw [no_inversion hp (Nat.zero_le _) (by intros; omega)]
  simp [eq]

end
end Xu
