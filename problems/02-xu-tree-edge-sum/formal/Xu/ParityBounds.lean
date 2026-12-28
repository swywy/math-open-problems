import Xu.Congruent

/-!
# Space to place the correcting leaves

Here the chosen minimum entry is at position A. Let P and R be the
forward and reverse moments. A slide by at least l is possible when
P + l(u+2) - lA dominates the forward Y moment and R - l(u+2)
dominates the reverse Y moment.
-/
namespace Xu
open Finset
noncomputable section
variable {α β : Type*} {s : Finset α} {t : Finset β}
  {x p : α → ℕ} {y q : β → ℕ} {i : α} {A L u b k : ℕ}

lemma small_margins {P R : ℕ}
    (ha : 2 ≤ A) (hl : 6*L ≤ A) (hu : 1 ≤ u)
    (hp : tri (A+1) * u ≤ P) (hr : tri (A+1) * u ≤ R) :
    A*A+2*A+4*(L*A) ≤ 4*(P+L*(u+2)) ∧
    A*A+2*A+4*(L*(u+2)) ≤ 4*R := by
  have ht : 2 * tri (A+1) = A*A+A := by rw [tri_succ]; nlinarith [tri_poly A]
  have hm := Nat.mul_le_mul_left (tri (A+1)) hu
  constructor
  · nlinarith [Nat.mul_le_mul_right A hl]
  · have e := congrArg (· * u) ht
    nlinarith [Nat.mul_le_mul_right u hl, Nat.mul_le_mul_left (A*A) hu,
      Nat.mul_le_mul_left A hu, Nat.mul_le_mul_left A ha]

lemma large_margins_of_min {P R : ℕ}
    (ha : 2 ≤ A) (hu : 2 ≤ u)
    (hp : tri (A+1) * u ≤ P) (hr : tri (A+1) * u ≤ R) :
    2*(A*A) ≤ 2*P ∧ A*A+A*(u+2) ≤ 2*R := by
  have ht : 2 * tri (A+1) = A*A+A := by rw [tri_succ]; nlinarith [tri_poly A]
  constructor <;> nlinarith [congrArg (· * u) ht, Nat.mul_le_mul_left (A*A) hu,
    Nat.mul_le_mul_left A ha]

lemma mom_almost_three [DecidableEq α] (hi : i ∈ s)
    (h1 : x i=1) (h3 : ∀ j ∈ s.erase i, 3 ≤ x j) (hinj : Set.InjOn p ↑s) :
    tri s.card * 3 ≤ mom s x p + p i * 2 := by
  have h : (∑ j ∈ s.erase i, p j) * 3 ≤ mom (s.erase i) x p := by
    rw [sum_mul]
    exact sum_le_sum (fun j hj => Nat.mul_le_mul_left _ (h3 j hj))
  have z := sum_positions_min hinj
  rw [← sum_erase_add _ _ hi] at z
  rw [mom_peel hi,h1]
  nlinarith

lemma last_middle [DecidableEq α] {j : α} (hi : i ∈ s)
    (hs : s.card = A+1) (hj : j ∈ s.erase i) (ha : 2 ≤ A) :
    ∃ p, Places s p (A+1) ∧ p i=A ∧ p j=A/2 := by
  have hc : (s.erase i).card = A := by have := card_erase_add_one hi; omega
  obtain ⟨r,hr,hjr⟩ := rank_prescribed hj (m:=A/2) (by omega)
  obtain ⟨p,hp,hpi,he⟩ := Places.insert_at_end hi hr
  rw [hs] at hp
  exact ⟨p,hp,hpi.trans hc,(he j hj).trans hjr⟩

lemma large_margins [DecidableEq α] (hi : i ∈ s)
    (hs : s.card = A+1) (ha : 2 ≤ A) (heven : 2 ∣ A)
    (hmin : ∀ j ∈ s, x i ≤ x j) (hodd : ∀ j ∈ s, x j%2=1)
    (hbig : ¬ ∀ j ∈ s, x j=1)
    (sp : Spacing (s.erase i) x A b A) :
    ∃ p, Places s p (A+1) ∧ p i=A ∧
      2*(A*A) ≤ 2*mom s x p ∧
      A*A+A*(x i+2) ≤ 2*mom s x (fun j => A-p j) := by
  obtain ⟨a,has,hax⟩ := sp.base
  obtain ⟨p,hp,hpi,_⟩ := last_middle hi hs has ha
  have ht : 2 * tri (A+1) = A*A+A := by rw [tri_succ]; nlinarith [tri_poly A]
  by_cases h2 : 2 ≤ x i
  · have h := mom_ge hp.inj hmin
    have h' := mom_ge hp.reverse.inj hmin
    rw [hs] at h h'
    exact ⟨p,hp,hpi,large_margins_of_min ha h2 h h'⟩
  have h1 : x i=1 := by have := hodd i hi; omega
  by_cases h3 : ∀ j ∈ s.erase i, 3 ≤ x j
  · have e := mom_almost_three hi h1 h3 hp.inj
    have e' := mom_almost_three hi h1 h3 hp.reverse.inj
    rw [hs,hpi] at e e'
    rw [Nat.sub_self] at e'
    refine ⟨p,hp,hpi,?_⟩
    rw [h1]
    constructor <;> nlinarith [Nat.mul_le_mul_left A ha]
  push Not at h3 hbig
  obtain ⟨j,hj,hjlt⟩ := h3
  obtain ⟨r,hr,hrx⟩ := hbig
  have hj1 : x j=1 := by have := hodd j (mem_of_mem_erase hj); omega
  have hr' : r ∈ s.erase i := mem_erase.mpr ⟨fun e => hrx (e ▸ h1),hr⟩
  have er := (sp.flat j hj).trans (sp.flat r hr').symm
  have hx : ∀ k ∈ s, 0 < x k := fun k hk => by have := hodd k hk; omega
  have hh : A+1 ≤ x r := by
    have := er.add_le_of_lt (by have := hx r hr; omega)
    omega
  obtain ⟨z,hz,hzi,hzr⟩ := last_middle hi hs hr' ha
  have e := mom_extra hr hx hh hz.inj
  have e' := mom_extra hr hx hh hz.reverse.inj
  rw [hs,hzr] at e e'
  rw [show A-A/2=A/2 by omega] at e'
  refine ⟨z,hz,hzi,?_⟩
  rw [h1]
  constructor <;> nlinarith [Nat.mul_le_mul_left A ha,
    congrArg (· * A) (show 2*(A/2)=A by omega)]

lemma even_block (t : Finset β) (y : β → ℕ)
    (he : ∀ j ∈ t, 2 ∣ y j) (hl : 0 < L) :
    ∃ q, Places t q (max t.card L + 1) ∧ 2*L ∣ mom t y q := by
  let w (j : β) := y j / 2
  obtain ⟨q,hq,hd⟩ := padded_zero t w hl (le_max_right t.card L) (le_max_left _ _)
  have eq : mom t y q = 2 * mom t w q := by
    rw [mom,mom,mul_sum]
    apply sum_congr rfl
    intro j hj
    rw [mul_left_comm 2,Nat.mul_div_cancel' (he j hj)]
  exact ⟨q,hq,eq.symm ▸ Nat.mul_dvd_mul_left 2 hd⟩

lemma compensate (hA : A = 2*L*k) (hk : k%2=1) (hb : b%2=1)
    (hu : u%2=1) :
    2*L ∣ L*(u+2)+tri A*b := by
  have z : u+2 ≡ k*b [MOD 2] := by
    unfold Nat.ModEq
    rw [Nat.mul_mod,hk,hb]
    omega
  have e : L*k + tri A = L*k*A := by
    have h := tri_poly A
    nlinarith [congrArg (· * A) hA]
  apply Nat.modEq_zero_iff_dvd.mp
  have ez : L*(u+2) ≡ L*(k*b) [MOD 2*L] := by rw [mul_comm 2]; exact z.mul_left' L
  apply (ez.add_right (tri A*b)).trans
  rw [← mul_assoc,← add_mul,e]
  exact (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
    (show 2*L ∣ A from ⟨k,hA⟩) (L*k)) b).modEq_zero_nat

end
end Xu
