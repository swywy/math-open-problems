import Xu.Modular

/-! Reducing the modulus by common differences and padding with zero entries. -/
namespace Xu
open Finset
noncomputable section
variable {α : Type*} {s : Finset α} {w : α → ℕ} {m n c b d a : ℕ}

/-- d is the largest common divisor of m and all weight differences.
The representative a is a minimum of the weights. -/
structure Spacing (s : Finset α) (w : α → ℕ) (m a d : ℕ) : Prop where
  base : ∃ i ∈ s, w i = a
  lower : ∀ i ∈ s, a ≤ w i
  dvd : d ∣ m
  flat : ∀ i ∈ s, w i ≡ a [MOD d]
  greatest : ∀ e, e ∣ m → ∀ r, (∀ i ∈ s, w i ≡ r [MOD e]) → e ∣ d

lemma exists_spacing (hs : s.Nonempty) (w : α → ℕ) (m : ℕ) :
    ∃ a d, Spacing s w m a d := by
  obtain ⟨i,hi,hmin⟩ := exists_min_image s w hs
  let g := s.gcd (fun j => w j - w i)
  refine ⟨w i,Nat.gcd g m,⟨i,hi,rfl⟩,hmin,Nat.gcd_dvd_right _ _,?_,?_⟩
  · intro j hj
    apply Nat.ModEq.symm
    rw [Nat.modEq_iff_dvd' (hmin j hj)]
    exact dvd_trans (Nat.gcd_dvd_left g m) (Finset.gcd_dvd hj)
  · intro e he r hr
    refine Nat.dvd_gcd (Finset.dvd_gcd ?_) he
    intro j hj
    exact (Nat.modEq_iff_dvd' (hmin j hj)).mp ((hr i hi).trans (hr j hj).symm)

lemma Spacing.pos (h : Spacing s w m a d) (hm : 0 < m) : 0 < d :=
  Nat.pos_of_dvd_of_pos h.dvd hm

lemma Spacing.compatible (h : Spacing s w m a d)
    (he : c + tri s.card * a ≡ b [MOD d]) : Compatible s w m c b := by
  intro e ed r hr
  obtain ⟨i,hi,hiw⟩ := h.base
  have er := hr i hi
  rw [hiw] at er
  exact ((er.symm.mul_left _).add_left _).trans (he.of_dvd (h.greatest e ed r hr))

lemma Spacing.arrange (h : Spacing s w m a d) (hm : 0 < m)
    (len : m/d < s.card) (he : c + tri s.card * a ≡ b [MOD d]) :
    ∃ p, Places s p s.card ∧ c + mom s w p ≡ b [MOD m] := by
  let z (i : α) := (w i - a)/d
  have hd := h.pos hm
  have hmul : d * (m/d) = m := Nat.mul_div_cancel' h.dvd
  have hq : 0 < m/d := Nat.div_pos (Nat.le_of_dvd hm h.dvd) hd
  have decomp (i : α) (hi : i ∈ s) : w i = a + d*z i := by
    have ed := (Nat.modEq_iff_dvd' (h.lower i hi)).mp (h.flat i hi).symm
    dsimp [z]
    rw [Nat.mul_div_cancel' ed,Nat.add_sub_of_le (h.lower i hi)]
  obtain ⟨t,ht⟩ := add_to_residue hm h.dvd he
  have cond : Compatible s z (m/d) 0 t := by
    intro f hf r hr
    have ef : d*f ∣ m := hmul ▸ Nat.mul_dvd_mul_left d hf
    have rel := h.compatible he (d*f) ef (a+d*r) (by
      intro i hi
      rw [decomp i hi]
      exact ((hr i hi).mul_left' d).add_left a)
    have eq := rel.trans (ht.of_dvd ef).symm
    rw [show c + tri s.card * (a+d*r) =
        (c+tri s.card*a)+d*(tri s.card*r) by ring] at eq
    rw [zero_add]
    exact Nat.ModEq.mul_left_cancel' hd.ne'
      (Nat.ModEq.add_left_cancel' (c+tri s.card*a) eq)
  obtain ⟨p,hp,hval⟩ := arrange_long hq len cond
  rw [zero_add] at hval
  have e := hval.mul_left' d
  rw [hmul] at e
  have score : mom s w p = tri s.card*a+d*mom s z p := by
    rw [← hp.sum,sum_mul,mom,mom,mul_sum,← sum_add_distrib]
    exact sum_congr rfl (fun i hi => by rw [decomp i hi]; ring)
  refine ⟨p,hp,?_⟩
  rw [score,← add_assoc]
  exact (e.add_left _).trans ht

lemma padded (s : Finset α) (w : α → ℕ) (hm : 0 < m) (hlen : m ≤ n)
    (hs : s.card ≤ n)
    (h : ∀ d, d ∣ m → (∀ i ∈ s, d ∣ w i) → d ∣ b) :
    ∃ p, Places s p (n+1) ∧ mom s w p ≡ b [MOD m] := by
  classical
  let u : Finset (α ⊕ ℕ) := s.image Sum.inl
  let v : Finset (α ⊕ ℕ) := (range (n+1-s.card)).image Sum.inr
  let W : α ⊕ ℕ → ℕ := Sum.elim w (fun _ => 0)
  have hd : Disjoint u v := by
    apply disjoint_left.mpr
    intro i hi hj
    obtain ⟨x,_,rfl⟩ := mem_image.mp hi
    obtain ⟨y,_,hxy⟩ := mem_image.mp hj
    cases hxy
  have hcard : (u ∪ v).card = n+1 := by
    rw [card_union_of_disjoint hd]
    dsimp [u,v]
    rw [card_image_of_injective _ Sum.inl_injective,
        card_image_of_injective _ Sum.inr_injective,card_range]
    omega
  have inc (i : α) (hi : i ∈ s) : Sum.inl i ∈ u ∪ v :=
    mem_union_left _ (mem_image_of_mem _ hi)
  have hzero : Sum.inr 0 ∈ u ∪ v :=
    mem_union_right _ (mem_image_of_mem _ (mem_range.mpr (by omega)))
  have cond : Compatible (u ∪ v) W m 0 b := by
    intro d hd r hr
    have hr0 : 0 ≡ r [MOD d] := hr _ hzero
    have db := h d hd (fun i hi =>
      Nat.modEq_zero_iff_dvd.mp ((hr _ (inc i hi)).trans hr0.symm))
    exact ((hr0.symm.mul_left _).add_left 0).trans (by simpa using db.zero_modEq_nat)
  obtain ⟨p,hp,ep⟩ := arrange_long hm (by omega : m < (u ∪ v).card) cond
  rw [hcard] at hp
  refine ⟨fun i => p (Sum.inl i),⟨fun i hi => hp.lt _ (inc i hi),?_⟩,?_⟩
  · intro i hi j hj e
    exact Sum.inl.inj (hp.inj (inc i hi) (inc j hj) e)
  · rw [zero_add,mom,sum_union hd] at ep
    dsimp only [u,v] at ep
    rw [sum_image Sum.inl_injective.injOn,sum_image Sum.inr_injective.injOn] at ep
    simpa [mom,W] using ep

lemma padded_zero (s : Finset α) (w : α → ℕ) (hm : 0 < m) (hlen : m ≤ n)
    (hs : s.card ≤ n) :
    ∃ p, Places s p (n+1) ∧ m ∣ mom s w p := by
  obtain ⟨p,hp,ep⟩ := padded s w hm hlen hs (b:=0) (fun _ _ _ => dvd_zero _)
  exact ⟨p,hp,Nat.modEq_zero_iff_dvd.mp ep⟩

end
end Xu
