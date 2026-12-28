import Xu.Swap

/-!
# Empty positions, leaves, and the degree sums of two special blocks
-/
namespace Xu
open Finset SimpleGraph
noncomputable section
variable {V : Type*} {S T D : Finset V} {w p q : V → ℕ} {k l : ℕ}

def active (S : Finset V) (w : V → ℕ) := S.filter fun i => 0 < w i

lemma active_sub (S : Finset V) (w : V → ℕ) : active S w ⊆ S := filter_subset _ _

lemma active_pos (i : V) (hi : i ∈ active S w) : 0 < w i := (mem_filter.mp hi).2

lemma inactive_zero {i : V} (hi : i ∈ S) (hn : i ∉ active S w) : w i = 0 :=
  by_contra fun e => hn (mem_filter.mpr ⟨hi,Nat.pos_of_ne_zero e⟩)

lemma active_mass (S : Finset V) (w : V → ℕ) : mass (active S w) w = mass S w :=
  sum_subset (active_sub S w) fun _ hi hn => inactive_zero hi hn

lemma active_moment (S : Finset V) (w p : V → ℕ) :
    mom (active S w) w p = mom S w p :=
  sum_subset (active_sub S w) fun _ hi hn => by rw [inactive_zero hi hn,mul_zero]

lemma extend_active (hp : Places (active S w) p S.card) :
    ∃ p', Places S p' S.card ∧ mom S w p' = mom (active S w) w p ∧
      ∀ i ∈ active S w, p' i = p i := by
  obtain ⟨p',hp',e⟩ := hp.extend (active_sub S w)
  exact ⟨p',hp',(active_moment S w p').symm.trans (mom_congr e),e⟩

lemma Places.at (hp : Places S p S.card) (hk : k<S.card) : ∃ i ∈ S, p i=k := by
  have ha := mem_range.mpr hk
  rw [← hp.full] at ha
  exact mem_image.mp ha

lemma Places.first_count (hp : Places S p S.card) (hl : l ≤ S.card) :
    (S.filter (fun i => p i < l)).card = l := by
  have inj : Set.InjOn p ↑(S.filter (fun i => p i < l)) :=
    hp.inj.mono (filter_subset _ _)
  have im : (S.filter (fun i => p i < l)).image p = range l := by
    rw [← filter_image (p:=fun i => i < l),hp.full]
    ext i
    simp only [mem_range,mem_filter]
    omega
  rw [← card_image_of_injOn inj,im,card_range]

lemma Places.last_count (hp : Places S p S.card) (hk : k ≤ S.card) :
    (S.filter (fun i => S.card ≤ p i+k)).card = k := by
  have e := card_filter_add_card_filter_not (s:=S) (fun i => p i < S.card-k)
  have f : S.filter (fun i => ¬ p i < S.card-k) = S.filter (fun i => S.card ≤ p i+k) := by
    ext i
    simp only [mem_filter]
    apply and_congr_right
    intro _
    omega
  rw [hp.first_count (Nat.sub_le _ _), f] at e
  omega

/-- Reserve an entire prefix for specified zero-weight vertices. -/
lemma reserve_first (hp : Places (active S w) p S.card)
    (hl : ∀ i ∈ active S w, l ≤ p i)
    (hd : D ⊆ S) (hc : D.card=l) (hz : ∀ i ∈ D, i ∉ active S w) :
    ∃ q, Places S q S.card ∧ mom S w q = mom (active S w) w p ∧
      (∀ i ∈ S, q i < l → i ∈ D) := by
  classical
  obtain ⟨r,hr⟩ := exists_places D
  let a := active S w
  let f (i : V) := if i ∈ a then p i else r i
  have e (i : V) (hi : i ∈ a) : f i = p i := if_pos hi
  have g (i : V) (hi : i ∈ D) : f i = r i := if_neg (hz i hi)
  have far (i : V) (hi : i ∈ a) (j : V) (hj : j ∈ D) : f j < f i := by
    rw [e i hi,g j hj]
    have := hl i hi
    have := hr.lt j hj
    omega
  have hsub : a ∪ D ⊆ S := union_subset (active_sub _ _) hd
  have hf : Places (a ∪ D) f S.card := by
    constructor
    · intro i hi
      rcases mem_union.mp hi with ha|hb
      · rw [e _ ha]; exact hp.lt _ ha
      · rw [g _ hb]; exact lt_of_lt_of_le (hr.lt _ hb) (card_le_card hd)
    · intro i hi j hj eq
      rcases mem_union.mp hi with ai|bi <;> rcases mem_union.mp hj with aj|bj
      · rw [e _ ai,e _ aj] at eq
        exact hp.inj ai aj eq
      · exact ((far i ai j bj).ne eq.symm).elim
      · exact ((far j aj i bi).ne eq).elim
      · rw [g _ bi,g _ bj] at eq
        exact hr.inj bi bj eq
  obtain ⟨q,hq,eq⟩ := hf.extend hsub
  refine ⟨q,hq,?_,?_⟩
  · rw [← active_moment]
    exact mom_congr fun i hi => (eq i (mem_union_left D hi)).trans (e i hi)
  · intro i hi hh
    obtain ⟨j,hj,hji⟩ := hr.at (show q i < D.card by omega)
    have er : q j = q i := (eq j (mem_union_right a hj)).trans ((g j hj).trans hji)
    exact hq.inj (hd hj) hi er ▸ hj

variable [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

lemma Rows.head_leaves (h : Rows G S T) (hq : Places T q T.card) (hl : l ≤ T.card)
    (hleaf : ∀ j ∈ T, q j < l → j ∉ active T (extra G)) :
    headDeg G T q l = l := by
  have e : headDeg G T q l = ∑ _j ∈ T with q _j < l, (1:ℕ) := by
    apply sum_congr rfl
    intro j hj
    obtain ⟨ht,hlt⟩ := mem_filter.mp hj
    rw [h.degree, inactive_zero ht (hleaf j ht hlt)]
  rw [e,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,hq.first_count hl]

lemma Rows.tail_two (h : Rows G S T) (hp : Places S p S.card) (hk : k ≤ S.card)
    (hx : ∀ i ∈ S, extra G i=1) :
    tailDeg G S p k = k*2 := by
  have e : tailDeg G S p k = ∑ _i ∈ S with S.card ≤ p _i+k, (2:ℕ) := by
    apply sum_congr rfl
    intro i hi
    rw [h.degree,hx i (mem_filter.mp hi).1]
  rw [e,sum_const,nsmul_eq_mul,Nat.cast_id,hp.last_count hk]

lemma Rows.tail_one (h : Rows G S T) (hp : Places S p S.card)
    {i : V} (hi : i ∈ S) (hpi : p i+1=S.card) :
    tailDeg G S p 1 = extra G i+1 := by
  have eq : S.filter (fun j => S.card ≤ p j+1) = {i} := by
    ext j
    simp only [mem_filter,mem_singleton]
    constructor
    · rintro ⟨hj,hj'⟩
      exact hp.inj hj hi (by have := hp.lt j hj; omega)
    · rintro rfl
      exact ⟨hi,hpi.ge⟩
  rw [tailDeg,eq,sum_singleton,h.degree]

lemma Rows.active_mass (h : Rows G S T) :
    Xu.mass (active S (extra G)) (extra G) + 1 = T.card := by
  rw [Xu.active_mass,h.mass]

end
end Xu
