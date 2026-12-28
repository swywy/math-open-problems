import Xu.Rank
/-!
# Weighted permutations on a cyclic group

The long-sequence cyclic case of Grynkiewicz, Philipp and Ponomarenko,
arXiv:1102.5351, Theorem 1.1. We prove the case we use here by deleting
one entry and rotating an interval. No results about additive combinatorics
are assumed.
-/
namespace Xu
open Finset
noncomputable section
variable {α : Type*} {s : Finset α} {w p : α → ℕ} {m n c b d : ℕ}

lemma sum_modeq {f g : α → ℕ} (h : ∀ i ∈ s, f i ≡ g i [MOD m]) :
    (∑ i ∈ s, f i) ≡ (∑ i ∈ s, g i) [MOD m] := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Nat.ModEq.rfl
  | @insert a s ha ih =>
    rw [sum_insert ha,sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih (fun i hi => h i (mem_insert_of_mem hi)))

lemma add_to_residue (hm : 0 < m) (hd : d ∣ m) (e : c ≡ b [MOD d]) :
    ∃ t, c + d * t ≡ b [MOD m] := by
  have h : c ≤ b + m*c := by nlinarith
  have e' := e.trans ((Nat.ModEq.modulus_mul_add (m:=m) (a:=c) (b:=b)).of_dvd hd).symm
  rw [Nat.add_comm (m*c)] at e'
  obtain ⟨t,ht⟩ := (Nat.modEq_iff_exists_eq_add h).mp e'
  refine ⟨t,?_⟩
  rw [← ht]
  exact Nat.ModEq.add_left_cancel' 0 (by simp)

lemma rotate_step (hm : 0 < m) (h : Nat.gcd n m < m)
    (e : c ≡ b [MOD Nat.gcd n m]) : ∃ t, c + t * n ≡ b [MOD m] := by
  obtain ⟨u,hu⟩ := add_to_residue hm (Nat.gcd_dvd_right n m) e
  obtain ⟨r,_,hr⟩ := Nat.exists_mul_mod_eq_gcd h
  have em : n*r ≡ Nat.gcd n m [MOD m] := by
    show n*r % m = Nat.gcd n m % m
    rw [hr,Nat.mod_eq_of_lt h]
  refine ⟨r*u, ?_⟩
  rw [show r*u*n = n*r*u by ring]
  exact ((em.mul_right u).add_left c).trans hu

lemma rot_places (h : Places s p m) (hm : 0 < m) (t : ℕ) :
    Places s (fun i => (p i + t) % m) m := by
  refine ⟨fun i _ => Nat.mod_lt _ hm,?_⟩
  intro i hi j hj eq
  have e : p i + t ≡ p j + t [MOD m] := eq
  exact h.inj hi hj ((Nat.ModEq.add_right_cancel' t e).eq_of_lt_of_lt (h.lt i hi) (h.lt j hj))

lemma rot_mom (s : Finset α) (w p : α → ℕ) (t m : ℕ) :
    mom s w (fun i => (p i+t)%m) ≡ mom s w p + t * mass s w [MOD m] := by
  rw [← mom_add]
  exact sum_modeq (fun i _ => (Nat.mod_modEq _ m).mul_right (w i))

/-- A necessary family of congruences, including the arbitrary offset c. -/
def Compatible (s : Finset α) (w : α → ℕ) (m c b : ℕ) : Prop :=
  ∀ d, d ∣ m → ∀ r, (∀ i ∈ s, w i ≡ r [MOD d]) → c + tri s.card * r ≡ b [MOD d]

lemma flat_mom (hp : Places s p s.card) (h : ∀ i ∈ s, w i ≡ c [MOD m]) :
    mom s w p ≡ tri s.card * c [MOD m] := by
  rw [← hp.sum, sum_mul]
  exact sum_modeq (fun i hi => (h i hi).mul_left _)

section Peel
variable [DecidableEq α] {a : α}

def Preserves (s : Finset α) (w : α → ℕ) (m : ℕ) (a : α) : Prop :=
  ∀ d, d ∣ m → ∀ r, (∀ i ∈ s.erase a, w i ≡ r [MOD d]) → w a ≡ r [MOD d]

lemma duplicate (hm : 0 < m) (hlen : m < s.card) (w : α → ℕ) :
    ∃ a ∈ s, Preserves s w m a := by
  have h : (range m).card < s.card := by simpa using hlen
  obtain ⟨a,ha,j,hj,hne,he⟩ :=
    exists_ne_map_eq_of_card_lt_of_maps_to h
      (f:=fun i => w i % m) (fun i _ => mem_range.mpr (Nat.mod_lt _ hm))
  have e : w a ≡ w j [MOD m] := he
  exact ⟨a,ha,fun d hd _ h => (e.of_dvd hd).trans
    (h j (mem_erase.mpr ⟨hne.symm,hj⟩))⟩

lemma mass_peel (ha : a ∈ s) (w : α → ℕ) :
    mass s w = mass (s.erase a) w + w a :=
  (sum_erase_add s w ha).symm

lemma mom_peel (ha : a ∈ s) (w p : α → ℕ) :
    mom s w p = mom (s.erase a) w p + p a * w a :=
  (sum_erase_add s (fun i => p i * w i) ha).symm

lemma choose_cut (hm : 0 < m) (hs : s.card = m+1)
    (hx : ¬ ∀ i ∈ s, w i ≡ mass s w [MOD m]) :
    ∃ a ∈ s, Preserves s w m a ∧ Nat.gcd (mass (s.erase a) w) m < m := by
  suffices ∃ a ∈ s, Preserves s w m a ∧ ¬ w a ≡ mass s w [MOD m] by
    obtain ⟨a,ha,he,hn⟩ := this
    refine ⟨a,ha,he,lt_of_le_of_ne (Nat.le_of_dvd hm (Nat.gcd_dvd_right _ _)) ?_⟩
    intro eq
    have dv := Nat.gcd_dvd_left (mass (s.erase a) w) m
    rw [eq] at dv
    apply hn
    rw [mass_peel ha]
    simpa using dv.zero_modEq_nat.add_right (w a)
  by_cases hy : ∃ j ∈ s, w j ≡ mass s w [MOD m]
  · obtain ⟨j,hj,he⟩ := hy
    push Not at hx
    obtain ⟨a,ha,hne⟩ := hx
    have hja : j ≠ a := by intro e; subst j; exact hne he
    refine ⟨a,ha,?_,hne⟩
    intro d hd r hr
    have hc : (s.erase a).card = m := by have := card_erase_add_one ha; omega
    have hv : mass (s.erase a) w ≡ 0 [MOD d] := by
      have hsum : mass (s.erase a) w ≡ (∑ _i ∈ s.erase a, r) [MOD d] := sum_modeq hr
      rw [sum_const,nsmul_eq_mul,hc] at hsum
      exact hsum.trans (dvd_mul_of_dvd_left hd r).modEq_zero_nat
    have ha' : w a ≡ mass s w [MOD d] := by
      rw [mass_peel ha]
      simpa using hv.symm.add_right (w a)
    exact ha'.trans ((he.of_dvd hd).symm.trans (hr j (mem_erase.mpr ⟨hja,hj⟩)))
  · obtain ⟨a,ha,hp⟩ := duplicate hm (by omega : m < s.card) w
    exact ⟨a,ha,hp,fun e => hy ⟨a,ha,e⟩⟩

lemma Compatible.peel (hc : Compatible s w m c b) (ha : a ∈ s)
    (hp : Preserves s w m a) (hd : d ∣ m) :
    Compatible (s.erase a) w d (c + (s.erase a).card * w a) b := by
  intro e he r hr
  have em := dvd_trans he hd
  have hz := hp e em r hr
  have co := hc e em r (by
    intro i hi
    by_cases h : i=a
    · subst i; exact hz
    · exact hr _ (mem_erase.mpr ⟨h,hi⟩))
  rw [← card_erase_add_one ha,tri_succ,add_mul] at co
  have eq := ((hz.mul_left (s.erase a).card).add_left c).add_right (tri (s.erase a).card*r)
  apply eq.trans
  rwa [add_assoc c,add_comm ((s.erase a).card*r)]

lemma lift_last (ha : a ∈ s) (hp : Places (s.erase a) p (s.erase a).card)
    (he : c + (s.erase a).card * w a + mom (s.erase a) w p ≡ b [MOD m]) :
    ∃ q, Places s q s.card ∧ c + mom s w q ≡ b [MOD m] := by
  obtain ⟨q,hq,hqa,hqr⟩ := Places.insert_at_end ha hp
  refine ⟨q,hq,?_⟩
  rw [mom_peel ha,hqa,mom_congr hqr,add_comm (mom _ _ _),← add_assoc]
  exact he
end Peel

/-- The unrestricted length form. The induction parameter is the number of entries. -/
theorem arrange_long (hm : 0 < m) (hlen : m < s.card) (hc : Compatible s w m c b) :
    ∃ p, Places s p s.card ∧ c + mom s w p ≡ b [MOD m] := by
  classical
  induction s using Finset.strongInductionOn generalizing m c with
  | _ s ih =>
    by_cases hflat : ∀ i ∈ s, w i ≡ mass s w [MOD m]
    · obtain ⟨p,hp⟩ := exists_places s
      exact ⟨p,hp,((flat_mom hp hflat).add_left c).trans (hc m (dvd_refl _) _ hflat)⟩
    by_cases hs : s.card = m+1
    · obtain ⟨a,ha,he,hg⟩ := choose_cut hm hs hflat
      let t := s.erase a
      let g := Nat.gcd (mass t w) m
      have htc : t.card=m := by dsimp [t]; have := card_erase_add_one ha; omega
      have gp : 0 < g := Nat.gcd_pos_of_pos_right _ hm
      have gd : g ∣ m := Nat.gcd_dvd_right _ _
      obtain ⟨p,hp,eq⟩ := ih t (erase_ssubset ha) gp (by rw [htc]; exact hg)
        (hc.peel ha he gd)
      obtain ⟨u,hu⟩ := rotate_step hm hg eq
      have rot := rot_places hp (show 0<t.card by omega) u
      rw [htc] at rot
      have hrot := (rot_mom t w p u m).add_left (c + t.card * w a)
      rw [← add_assoc] at hrot
      apply lift_last ha (p:=fun i => (p i + u) % m)
      · change Places t _ t.card
        rw [htc]
        exact rot
      · exact hrot.trans hu
    · obtain ⟨a,ha,he⟩ := duplicate hm hlen w
      have hlen' : m < (s.erase a).card := by have := card_erase_add_one ha; omega
      obtain ⟨p,hp,eq⟩ := ih _ (erase_ssubset ha) hm hlen' (hc.peel ha he (dvd_refl m))
      exact lift_last ha hp eq

end
end Xu
