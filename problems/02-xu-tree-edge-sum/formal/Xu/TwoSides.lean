import Xu.Join

/-!
# Construction when there is at least one leaf on each side
-/
namespace Xu
open Finset
noncomputable section
variable {α β : Type*} {s : Finset α} {t : Finset β}
  {x : α → ℕ} {y : β → ℕ} {A B : ℕ}

lemma tight_bound {k : ℕ} (hk : 2 ≤ k) (hka : 2*k ≤ A) :
    k*A ≤ tri A + tri k * 2 := by
  have h := tri_poly A
  have g := tri_poly k
  by_cases he : 2*k = A
  · subst A
    nlinarith [Nat.mul_le_mul_left k hk]
  · nlinarith [Nat.mul_le_mul_left A (show 2*k+1 ≤ A by omega)]

/-- Tight case A=|s|. Each positive y is at least two, and there
are at least two of them. -/
lemma tight_case (hx : ∀ i ∈ s, 0 < x i) (hy : ∀ j ∈ t, 2 ≤ y j)
    (ht : 2 ≤ t.card) (hs : s.card = mass t y) : Balanced s t x y := by
  let A := mass t y
  let B := mass s x
  let g := s.gcd x
  have htA : 2*t.card ≤ A := by simpa [mul_comm,A] using (mass_ge hy)
  have ha : 0 < A := by omega
  have sg (i : α) (hi : i ∈ s) : g ∣ x i := Finset.gcd_dvd hi
  have gd (i : α) (hi : i ∈ s) : g ≤ x i := Nat.le_of_dvd (hx i hi) (sg i hi)
  have gp : 0 < g := by
    obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < s.card)
    exact Nat.pos_of_dvd_of_pos (sg i hi) (hx i hi)
  obtain ⟨r,hr⟩ := exists_places t
  let z (i : β) := r i + 1
  have hz : Places t z (t.card+1) := hr.add 1
  let q (i : β) := z i * g
  have hq : Places t q (t.card*g+1) := by
    refine ⟨fun i hi => Nat.lt_succ_iff.mpr (Nat.mul_le_mul_right _ (hz.le hi)),?_⟩
    intro i hi j hj e
    exact hz.inj hi hj (Nat.eq_of_mul_eq_mul_right gp e)
  have qg : mom t y q = mom t y z * g := by
    rw [mom,mom,sum_mul]
    apply sum_congr rfl
    intro i hi
    dsimp [q]; ring
  have hqg : g ∣ mom t y q := qg ▸ dvd_mul_left _ _
  obtain ⟨p,hp,he⟩ := padded s x ha (le_refl A) hs.le
    (b:=mom t y q) (fun d _ dh => dvd_trans (Finset.dvd_gcd dh) hqg)
  have hmin := mom_ge hp.inj gd
  have hmax := mom_cap hp gd
  have ymin := mom_ge hz.inj hy
  have ymax := mom_cap hz hy
  have al := tight_bound ht htA
  change s.card = A at hs
  rw [hs] at hmin hmax
  change mom t y z + tri t.card * 2 ≤ t.card * A at ymax
  have hlo : mom t y q + 0*A ≤ mom s x p := by
    rw [qg,zero_mul,add_zero]
    exact le_trans (Nat.mul_le_mul_right g (by omega)) hmin
  have hhi : mom s x p + t.card*g*A ≤ mom t y q + B*A := by
    rw [qg]
    dsimp only [B]
    nlinarith [Nat.mul_le_mul_right g (show t.card*A ≤ mom t y z + tri A by omega)]
  obtain ⟨q',hq',hup,eq⟩ := slide (t:=t) (y:=y) rfl ha hq he.symm hlo hhi
  refine ⟨p,q',hp,hq',?_,eq.symm⟩
  intro i hi
  have qpos : 0 < q i := Nat.mul_pos (Nat.succ_pos _) gp
  have := hup i hi
  omega

/-- Terminal case with a single nonzero entry on the second side. -/
lemma one_second {j : β} (hx : ∀ i ∈ s, 0 < x i) (h : 2 ≤ s.card)
    (hs : s.card ≤ y j) : Balanced s {j} x y := by
  have hpos : 0 < y j := by omega
  obtain ⟨p,hp,hd⟩ := padded_zero s x hpos (le_refl _) hs
  obtain ⟨l,he⟩ := hd
  have h0 := mom_pos_of_two hx h hp.inj
  have hl : 0 < l := by rw [he] at h0; exact Nat.pos_of_mul_pos_left h0
  have hle : l ≤ mass s x := by
    apply Nat.le_of_mul_le_mul_left _ hpos
    rw [← he]
    exact mom_le hp x
  refine ⟨p,fun _ => l,?_,⟨fun _ _ => by omega,?_⟩,fun _ _ => hl,?_⟩
  · simpa [mass] using hp
  · intro i hi k hk _
    simp only [Finset.mem_coe,mem_singleton] at hi hk
    exact hi.trans hk.symm
  · rw [he,mom,sum_singleton,mul_comm]

lemma select_block {v a : ℕ} (hv : 2 ≤ v) (ha : a+1 < s.card)
    (hc : s.card < a+v) (hb : 0 < a) (x : α → ℕ) :
    ∃ u ⊆ s, ∃ r, u.Nonempty ∧ Places u r (v+1) ∧ (∀ i ∈ u, 0 < r i) ∧
      v ∣ mom u x r ∧ s.card ≤ u.card+a ∧ u.card+a ≤ s.card+1 := by
  let k := s.card - a + 1
  have hk : k ≤ s.card := by dsimp [k]; omega
  have hvk : k ≤ v := by dsimp [k]; omega
  obtain ⟨u,hu,he⟩ := exists_subset_card_eq hk
  obtain ⟨r,hr,hd⟩ := padded_zero u x (by omega : 0 < v) (le_refl _) (he ▸ hvk : u.card ≤ v)
  obtain ⟨u',hs,hc',hz,hm⟩ := drop_zero u x r hr.inj
  have := card_le_card hs
  dsimp only [k] at he
  refine ⟨u',hs.trans hu,r,card_pos.mp (by omega),hr.mono hs (le_refl _),hz,?_,
    by omega,by omega⟩
  rw [hm]
  exact hd

theorem balance_two (hx : ∀ i ∈ s, 0 < x i) (hy : ∀ j ∈ t, 0 < y j)
    (hst : t.card ≤ s.card) (hs : s.card ≤ mass t y) :
    Balanced s t x y := by
  classical
  induction t using Finset.strongInductionOn generalizing s with
  | _ t ih =>
    rcases t.eq_empty_or_nonempty with rfl|ht
    · have h : s=∅ := card_eq_zero.mp (by simpa [mass] using hs)
      subst s
      exact ⟨fun _ => 0,fun _ => 0,⟨by simp,by simp⟩,⟨by simp,by simp⟩,by simp,by simp [mom]⟩
    obtain ⟨j,hj,hmin⟩ := exists_min_image t y ht
    let v := y j
    let a := mass (t.erase j) y
    have hv : 0 < v := hy j hj
    have ha : mass t y = a+v := mass_peel hj y
    have ht' := card_erase_add_one hj
    have hy' (i : β) (hi : i ∈ t.erase j) := hy i (mem_of_mem_erase hi)
    have stp : 0 < s.card := lt_of_lt_of_le (card_pos.mpr ht) hst
    by_cases hsmall : s.card ≤ a+1
    · obtain ⟨i,hi⟩ := card_pos.mp stp
      have hs1 : ({i} : Finset α) ⊆ s := singleton_subset_iff.mpr hi
      have he : (s \ {i}).card + 1 = s.card := by
        rw [sdiff_singleton_eq_erase]; exact card_erase_add_one hi
      have recH := ih (t.erase j) (erase_ssubset hj)
        (s:=s \ {i}) (fun k hk => hx k (mem_sdiff.mp hk).1) hy'
        (by omega) (by change _ ≤ a; omega)
      refine join_blocks hj hs1 hx hv (singleton_nonempty i)
        (r:=fun _ => v) ⟨?_,?_⟩ (fun _ _ => hv) ?_ recH
      · intro _ _; exact Nat.lt_succ_self _
      · intro i' hi' k hk _
        simp only [Finset.mem_coe,mem_singleton] at hi' hk
        exact hi'.trans hk.symm
      · simp [mom,v]
    have hv2 : 2 ≤ v := by omega
    by_cases hone : t.card=1
    · have het : t = {j} := by
        exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr hj)
          (by simp [hone])).symm
      rw [het] at hs ⊢
      exact one_second hx (by omega) (by simpa [mass] using hs)
    have ht2 : 2 ≤ t.card := by omega
    have hy2 (k : β) (hk : k ∈ t) : 2 ≤ y k := le_trans hv2 (hmin k hk)
    by_cases htight : s.card=mass t y
    · exact tight_case hx hy2 ht2 htight
    have ha2 : (t.erase j).card * 2 ≤ a :=
      mass_ge (fun k hk => hy2 k (mem_of_mem_erase hk))
    obtain ⟨u,hu,r,hn,hr,hr0,hd,hc1,hc2⟩ :=
      select_block hv2 (by omega : a+1 < s.card) (by omega : s.card < a+v) (by omega) x
    have hcs := card_sdiff_of_subset hu
    have hle := card_le_card hu
    have recH := ih (t.erase j) (erase_ssubset hj)
      (s:=s \ u) (fun k hk => hx k (mem_sdiff.mp hk).1) hy' (by omega)
      (by change _ ≤ a; omega)
    exact join_blocks hj hu hx hv hn hr hr0 hd recH

end
end Xu
