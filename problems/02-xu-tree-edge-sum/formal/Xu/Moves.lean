import Xu.Slots
import Xu.Parity
import Xu.TwoSides

/-!
# Realizing the two exceptional arithmetic cases on actual graph vertices
-/
namespace Xu
open Finset SimpleGraph
noncomputable section
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S T : Finset V} {p q : V → ℕ} {k l : ℕ} {i j : V}

lemma Rows.exchange_many (h : Rows G S T)
    (hv : Offset S (active T (extra G)) (extra G) (extra G)) : Solved G := by
  classical
  obtain ⟨i,hi,l,p,r,hl,spare,hp,hpi,hr,hlo,eq⟩ := hv
  rw [h.flip.active_mass] at hp
  have hlast : p i + 1 = S.card := (congrArg (·+1) hpi).trans h.flip.active_mass
  rw [h.mass] at hr spare
  let t := active T (extra G)
  have room : l ≤ (T \ (t ∪ G.neighborFinset i)).card := by
    have ub := card_union_le t (G.neighborFinset i)
    rw [card_neighborFinset_eq_degree,h.degree] at ub
    apply le_trans _ (le_card_sdiff _ _)
    change l + t.card + extra G i + 1 ≤ T.card at spare
    omega
  obtain ⟨D,hD,hc⟩ := exists_subset_card_eq room
  have sub : D ⊆ T := hD.trans sdiff_subset
  have hz (a : V) (ha : a ∈ D) : a ∉ t :=
    fun e => (mem_sdiff.mp (hD ha)).2 (mem_union_left _ e)
  obtain ⟨q,hq,mq,hfirst⟩ := reserve_first hr hlo sub hc hz
  have hc' : l ≤ T.card := hc ▸ card_le_card sub
  have leaves := h.head_leaves hq hc' fun a ha he => hz a (hfirst a ha he)
  have h1 : 1 ≤ S.card := by omega
  have inv : inverted G S T p q 1 l = 0 := by
    apply no_inversion hp h1
    intro a ha b hb hab e f
    have same := hp.inj ha hi (by have := hp.lt a ha; omega)
    subst a
    exact (mem_sdiff.mp (hD (hfirst b hb f))).2
      (mem_union_right _ ((G.mem_neighborFinset i b).mpr hab))
  apply h.by_exchange hp hq h1 hc'
  rw [inv,h.tail_one hp hi hlast,leaves,mq,eq]
  ring

/-- A prefix consisting of a single leaf. Its unique neighbor is either
outside the exchanged block or is the first vertex of that block. -/
lemma Rows.exchange_one (h : Rows G S T)
    (hx : ∀ a ∈ S, extra G a = 1)
    (hq : Places T q T.card) (hleaf : ∀ b ∈ T, 0 < extra G b → 0 < q b)
    (ht : 0 < T.card) (hk : k < S.card)
    (he : mom T (extra G) q = tri S.card+3*k ∨
        (0 < k ∧ mom T (extra G) q+2 = tri S.card+3*k)) : Solved G := by
  classical
  obtain ⟨j,hj,qj⟩ := hq.at ht
  have hj0 : extra G j=0 := by
    by_contra ne
    have := hleaf j hj (Nat.pos_of_ne_zero ne)
    omega
  have hd : G.degree j=1 := by rw [h.degree,hj0]
  obtain ⟨i,ha,hunique⟩ := degree_eq_one_iff_existsUnique_adj.mp hd
  have hi : i ∈ S := h.bp.symm.mem_of_mem_adj hj ha
  have single (a : V) (b : V) (hb : b ∈ T) (hab : G.Adj a b) (h1 : q b < 1) :
      a=i ∧ b=j := by
    have e := hq.inj hb hj (by omega)
    subst b
    exact ⟨hunique a hab.symm,rfl⟩
  have head := h.head_leaves hq (show 1 ≤ T.card from ht) (by
    intro b hb hlt hmem
    have := hleaf b hb (active_pos b hmem)
    omega)
  have score (p : V → ℕ) (hp : Places S p S.card) : mom S (extra G) p = tri S.card := by
    rw [← hp.sum,mom]
    exact sum_congr rfl (fun a ha => by rw [hx a ha,mul_one])
  rcases he with e|⟨hk0,e⟩
  · obtain ⟨p,hp,hpi⟩ := rank_prescribed hi (m:=0) (by omega)
    have inv : inverted G S T p q k 1=0 := by
      apply no_inversion hp hk.le
      intro a _ b hb hab htail hpref
      have ea := (single a b hb hab hpref).1
      rw [ea,hpi] at htail
      omega
    apply h.by_exchange hp hq hk.le (show 1 ≤ T.card from ht)
    rw [inv,score p hp,h.tail_two hp hk.le hx,head,e]
    ring
  · obtain ⟨p,hp,hpi⟩ := rank_prescribed hi (m:=S.card-k) (by omega)
    have inv : inverted G S T p q k 1=1 := by
      unfold inverted
      have hv : (i,j) ∈ links G S T := mem_links.mpr ⟨⟨hi,hj⟩,ha.symm⟩
      rw [sum_eq_single_of_mem (i,j) hv]
      · change lower S.card k 1 (p i) - upper S.card k 1 (q j) = 1
        rw [lower,upper,qj,hpi,if_pos (by omega),if_pos (by omega)]
        omega
      · intro z hz ne
        obtain ⟨⟨hs,ht⟩,adj⟩ := mem_links.mp hz
        apply Nat.sub_eq_zero_of_le
        by_contra! he
        have h1 := (crossing (hp.lt _ hs) hk.le he).2
        obtain ⟨ea,eb⟩ := single _ _ ht adj h1
        exact ne (Prod.ext ea eb)
    apply h.by_exchange hp hq hk.le (show 1 ≤ T.card from ht)
    rw [inv,score p hp,h.tail_two hp hk.le hx,head]
    omega

lemma Rows.uniform (h : Rows G S T) (hx : ∀ i ∈ S, extra G i = 1) : Solved G := by
  let t := active T (extra G)
  let A := Xu.mass t (extra G)
  have hs : A+1=S.card := h.flip.active_mass
  have hb : Xu.mass S (extra G)=S.card := by
    rw [Xu.mass, sum_congr rfl hx, sum_const, nsmul_eq_mul, Nat.cast_id, mul_one]
  have ht : A+2=T.card := by have := h.mass; omega
  have hex : ∃ r k, Places t r (A+2) ∧ (∀ j ∈ t, 0 < r j) ∧ k ≤ A ∧
      (mom t (extra G) r = tri (A+1)+3*k ∨
       (0 < k ∧ mom t (extra G) r + 2 = tri (A+1)+3*k)) := by
    by_cases e : A=0
    · have hzero : t=∅ := by
        have hle : t.card ≤ A := card_le_mass active_pos
        exact card_eq_zero.mp (by omega)
      rw [e,hzero]
      exact ⟨fun _ => 0,0,⟨by simp,by simp⟩,by simp,le_rfl,.inl (by simp [mom,tri])⟩
    exact uniform_positions active_pos rfl (Nat.pos_of_ne_zero e)
  obtain ⟨r,k,hr,hr0,hk,eq⟩ := hex
  rw [ht] at hr
  obtain ⟨q,hq,mq,hqr⟩ := extend_active hr
  apply h.exchange_one (k:=k) hx hq _ (by omega) (by omega)
  · rw [mq,← hs]
    exact eq
  · intro b hb hpos
    have hbt : b ∈ t := mem_filter.mpr ⟨hb,hpos⟩
    rw [hqr b hbt]
    exact hr0 b hbt

lemma Rows.full (h : Rows G S T) (hx : ∀ i ∈ S, 0 < extra G i) : Solved G := by
  by_cases hone : ∀ a ∈ S, extra G a=1
  · exact h.uniform hone
  rcases full_row h.flip.active_mass.symm hx active_pos hone with ⟨p,q,hp,hq,eq⟩|off
  · rw [h.flip.active_mass] at hp
    rw [h.mass] at hq
    obtain ⟨r,hr,er,_⟩ := extend_active hq
    exact h.by_equal hp hr (eq.trans er.symm)
  · exact h.exchange_many off

lemma Rows.sparse (h : Rows G S T)
    (hle : (active T (extra G)).card ≤ (active S (extra G)).card)
    (hlt : (active S (extra G)).card < S.card) : Solved G := by
  have hs : (active S (extra G)).card ≤ Xu.mass (active T (extra G)) (extra G) := by
    have := h.flip.active_mass
    omega
  obtain ⟨p,q,hp,hq,_,eq⟩ := balance_two active_pos active_pos hle hs
  rw [h.flip.active_mass] at hp
  rw [h.active_mass] at hq
  obtain ⟨p',hp',ep,_⟩ := extend_active hp
  obtain ⟨q',hq',eq',_⟩ := extend_active hq
  exact h.by_equal hp' hq' (ep.trans (eq.trans eq'.symm))

theorem Rows.solve (h : Rows G S T) : Solved G := by
  by_cases hs : (active S (extra G)).card < S.card
  · by_cases ht : (active T (extra G)).card < T.card
    · rcases le_total (active S (extra G)).card (active T (extra G)).card with hle|hle
      · exact h.flip.sparse hle ht
      · exact h.sparse hle hs
    · have e := eq_of_subset_of_card_le (active_sub T (extra G)) (le_of_not_gt ht)
      exact h.flip.full fun i hi => active_pos i (e.symm ▸ hi)
  · have e := eq_of_subset_of_card_le (active_sub S (extra G)) (le_of_not_gt hs)
    exact h.full fun i hi => active_pos i (e.symm ▸ hi)

end
end Xu
