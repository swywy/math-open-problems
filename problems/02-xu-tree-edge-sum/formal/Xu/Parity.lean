import Xu.ParityBounds

/-!
# Correcting the exceptional residue by moving several leaves
-/
namespace Xu
open Finset
noncomputable section
variable {α β : Type*} {s : Finset α} {t : Finset β}
  {x p : α → ℕ} {y q : β → ℕ} {i : α} {A L a D b N C : ℕ}

lemma end_score [DecidableEq α] (hi : i ∈ s) (hpi : p i=A)
    (h : C + mom (s.erase i) x p ≡ N [MOD A]) :
    mom s x p + C ≡ N [MOD A] := by
  rw [mom_peel hi,hpi,add_comm _ C,← add_assoc]
  have e := (dvd_mul_right A (x i)).modEq_zero_nat.add_left (C+mom (s.erase i) x p)
  rw [add_zero] at e
  exact e.trans h

lemma offset_order [DecidableEq α] (hi : i ∈ s)
    (hs : s.card=A+1) (ha : 2 ≤ A) (hl : 0 < L)
    (hL : 2*L ∣ A) (hsmall : 2*L ≠ A → 6*L ≤ A)
    (hmin : ∀ j ∈ s, x i ≤ x j) (hodd : ∀ j ∈ s, x j%2=1)
    (hbig : ¬ ∀ j ∈ s, x j=1)
    (sp : Spacing (s.erase i) x A b (2*L))
    (he : L*(x i+2)+tri A*b ≡ mom t y q [MOD 2*L])
    (hm : mass t y = A) (hy : ∀ j ∈ t, 2 ≤ y j)
    (hq : Places t q (max t.card L+1)) :
    ∃ p, Places s p (A+1) ∧ p i=A ∧
      mom s x p + L*(x i+2) ≡ mom t y q [MOD A] ∧
      mom t y q + L*A ≤ mom s x p + L*(x i+2) ∧
      mom s x p + L*(x i+2) + max t.card L*A ≤ mom t y q + mass s x*A := by
  have hc : (s.erase i).card = A := by have := card_erase_add_one hi; omega
  have ht : 2*t.card ≤ A := by simpa [hm,mul_comm] using mass_ge hy
  have hle := Nat.le_of_dvd (show 0<A by omega) hL
  by_cases h : 2*L=A
  · rw [h] at sp he
    obtain ⟨p,hp,hpi,hlo,hhi⟩ := large_margins hi hs ha (by omega) hmin hodd hbig sp
    have hp' : Places (s.erase i) p (s.erase i).card := by
      rw [hc]
      refine ⟨?_,hp.inj.mono (erase_subset _ _)⟩
      intro j hj
      obtain ⟨hne,hjs⟩ := mem_erase.mp hj
      exact lt_of_le_of_ne (hp.le hjs) (fun e => hne (hp.inj hjs hi (e.trans hpi.symm)))
    have e := flat_mom hp' sp.flat
    rw [hc] at e
    have hscore := end_score hi hpi ((e.add_left _).trans he)
    have hqcap := mom_le hq y
    rw [hm] at hqcap
    have cap := half_cap ht hle
    have hrev := mom_rev hp x
    refine ⟨p,hp,hpi,hscore,?_,?_⟩
    · nlinarith [Nat.mul_le_mul_right A hle]
    · nlinarith [congrArg (· * (x i+2)) h]
  · have h6 := hsmall h
    have len : A / (2*L) < (s.erase i).card := by
      rw [hc]
      exact Nat.div_lt_self (by omega) (by omega)
    obtain ⟨r,hr,er⟩ := sp.arrange (by omega) len (c:=L*(x i+2)) (b:=mom t y q)
      (by rw [hc]; exact he)
    obtain ⟨p,hp,hpi,epi⟩ := Places.insert_at_end hi hr
    rw [hc] at hpi
    rw [hs] at hp
    have e := end_score (x:=x) (N:=mom t y q) (C:=L*(x i+2)) hi hpi
      (by rw [mom_congr epi]; exact er)
    have h0 := mom_ge hp.inj hmin
    have h1 := mom_ge hp.reverse.inj hmin
    rw [hs] at h0 h1
    obtain ⟨hlo,hhi⟩ := small_margins ha h6 (by have := hodd i hi; omega) h0 h1
    have cap := third_cap ht h6
    have hqmin := mom_ge hq.inj hy
    have hqmax := mom_cap hq hy
    rw [hm] at hqmax
    have hrev := mom_rev hp x
    refine ⟨p,hp,hpi,e,?_,?_⟩
    · omega
    · rw [mul_comm (mass s x)]
      omega

lemma offset_case (ha : 0 < A) (hs : s.card=A+1) (hm : mass t y=A)
    (hx : ∀ i ∈ s, 0 < x i) (hy : ∀ j ∈ t, 0 < y j)
    (hbig : ¬ ∀ i ∈ s, x i = 1)
    (sp : Spacing s x A a D)
    (fail : ¬ ∀ d, d ∣ D → (∀ j ∈ t, d ∣ y j) → d ∣ tri (A+1)*a) :
    Offset s t x y := by
  classical
  obtain ⟨d,hd,d2,hodd,hxodd,hyeven⟩ := obstruction sp fail
  have hdA := dvd_trans hd sp.dvd
  have ha2 : 2 ≤ A := Nat.le_of_dvd ha (dvd_trans d2 hdA)
  obtain ⟨i,hi,hi'⟩ := sp.base
  have hmin (j : α) (hj : j ∈ s) : x i ≤ x j := hi'.symm ▸ sp.lower j hj
  have hc : (s.erase i).card = A := by have := card_erase_add_one hi; omega
  obtain ⟨b,e,sp'⟩ := exists_spacing (card_pos.mp (by omega : 0 < (s.erase i).card)) x A
  have hde : d ∣ e := sp'.greatest d hdA a
    (fun j hj => (sp.flat j (mem_of_mem_erase hj)).of_dvd hd)
  obtain ⟨L,hL⟩ := dvd_trans d2 hde
  subst e
  have hl : 0<L := by have := sp'.pos ha; omega
  have hdv := sp'.dvd
  obtain ⟨k,hk⟩ := hdv
  have hkodd : k%2=1 := by
    obtain ⟨r,hr⟩ := hde
    have eq : A=d*(r*k) := by rw [hk,hr,mul_assoc]
    have hf := hodd (r*k) eq
    rw [Nat.mul_mod] at hf
    by_contra hn
    rw [show k%2=0 by omega,mul_zero] at hf
    contradiction
  have hsmall : 2*L ≠ A → 6*L ≤ A := by
    intro h
    have hk1 : k ≠ 1 := by intro ek; rw [ek,mul_one] at hk; exact h hk.symm
    nlinarith [Nat.mul_le_mul_left (2*L) (show 3 ≤ k by omega)]
  have hb : b%2=1 := by
    obtain ⟨j,hj,hb⟩ := sp'.base
    rw [← hb]
    exact hxodd j (mem_of_mem_erase hj)
  obtain ⟨q,hq,dq⟩ := even_block t y hyeven hl
  have hmod := (compensate hk hkodd hb (hxodd i hi)).modEq_zero_nat.trans dq.zero_modEq_nat
  have hy2 (j : β) (hj : j ∈ t) : 2 ≤ y j := Nat.le_of_dvd (hy j hj) (hyeven j hj)
  obtain ⟨p,hp,hpi,he,lo,up⟩ := offset_order hi hs ha2 hl sp'.dvd hsmall hmin
    hxodd hbig sp' hmod hm hy2 hq
  obtain ⟨q',hq',hlq,eq⟩ := slide hm ha hq he.symm lo up
  have hle := Nat.le_of_dvd ha sp'.dvd
  have ht := mass_ge hy2
  have hmass := mass_ge hmin
  rw [hs] at hmass
  have spare : L + t.card + x i + 1 ≤ mass s x + 1 := by
    nlinarith [Nat.le_mul_of_pos_right A (hx i hi)]
  refine ⟨i,hi,L,p,q',hl,spare,hm.symm ▸ hp,hpi.trans hm.symm,hq',?_,eq⟩
  intro j hj
  have := hlq j hj
  omega

/-- Full first row. Excludes all unit entries, treated in Xu.Uniform. -/
theorem full_row (hs : s.card=mass t y+1)
    (hx : ∀ i ∈ s, 0 < x i) (hy : ∀ j ∈ t, 0 < y j)
    (hbig : ¬ ∀ i ∈ s, x i = 1) :
    Exact s t x y ∨ Offset s t x y := by
  by_cases h : mass t y=0
  · left
    have ht : t=∅ := card_eq_zero.mp (by have := card_le_mass hy; omega)
    subst t
    obtain ⟨p,hp⟩ := exists_places s
    rw [hs] at hp
    refine ⟨p,fun _ => 0,hp,⟨by simp,by simp⟩,?_⟩
    simp only [mom,sum_empty]
    exact sum_eq_zero fun i hi => by rw [show p i=0 by have := hp.le hi; omega,zero_mul]
  have ha := Nat.pos_of_ne_zero h
  obtain ⟨a,d,sp⟩ := exists_spacing (card_pos.mp (by omega : 0 < s.card)) x (mass t y)
  by_cases ok : ∀ e, e ∣ d → (∀ j ∈ t, e ∣ y j) → e ∣ tri (mass t y+1)*a
  · exact Or.inl (congruent_case ha hs rfl hx hy hbig sp ok)
  · exact Or.inr (offset_case ha hs rfl hx hy hbig sp ok)

end
end Xu
