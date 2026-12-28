import Xu.Uniform

/-!
# Bounds for lifting residues to integer moments
-/
namespace Xu
open Finset
noncomputable section
variable {α : Type*} {s : Finset α} {x p : α → ℕ} {A B d m a : ℕ}

lemma rank_prescribed {i : α} (hi : i ∈ s) (hr : m < s.card) :
    ∃ p, Places s p s.card ∧ p i=m := by
  classical
  obtain ⟨p,hp⟩ := exists_places s
  let e := Equiv.swap (p i) m
  refine ⟨fun j => e (p j),⟨?_,?_⟩,Equiv.swap_apply_left _ _⟩
  · intro j hj
    have := hp.lt i hi
    have := hp.lt j hj
    simp only [e,Equiv.swap_apply_def]
    split_ifs <;> omega
  · intro j hj k hk eq
    exact hp.inj hj hk (e.injective eq)

/-- Bound both directions of a weighted layout by the same number. -/
def Room (s : Finset α) (x p : α → ℕ) (A B : ℕ) : Prop :=
  B ≤ mom s x p ∧ B + mom s x p ≤ A * mass s x

lemma room_of_bounds (hp : Places s p (A+1))
    (h : ∀ q, Places s q (A+1) → B ≤ mom s x q) : Room s x p A B := by
  have := mom_rev hp x
  have := h _ hp.reverse
  exact ⟨h _ hp,by omega⟩

lemma room_basic (hp : Places s p (A+1)) (hx : ∀ i ∈ s, m ≤ x i) :
    Room s x p A (tri s.card*m) :=
  room_of_bounds hp fun _ hq => mom_ge hq.inj hx

lemma room_one (hp : Places s p (A+1)) (h : s.card=A+1)
    (hx : ∀ i ∈ s, 0 < x i) : Room s x p A (tri (A+1)) := by
  simpa only [h,mul_one] using room_basic hp (m:=1) hx

lemma mom_extra {i : α} (hi : i ∈ s) (h : ∀ j ∈ s, 0 < x j)
    (hh : A+1 ≤ x i) (hinj : Set.InjOn p ↑s) :
    tri s.card + p i * A ≤ mom s x p := by
  classical
  have hlo := sum_positions_min hinj
  have hw : (∑ j ∈ s.erase i, p j) ≤ mom (s.erase i) x p := by
    apply sum_le_sum
    intro j hj
    exact Nat.le_mul_of_pos_right _ (h _ (mem_of_mem_erase hj))
  rw [← sum_erase_add _ _ hi] at hlo
  rw [mom_peel hi]
  nlinarith [Nat.mul_le_mul_left (p i) hh]

lemma room_middle {i : α} (hi : i ∈ s) (hs : s.card=A+1) (h : ∀ j ∈ s, 0 < x j)
    (hh : A+1 ≤ x i) (hp : Places s p (A+1)) (he : p i = A/2) :
    Room s x p A (A*A) := by
  have h0 := mom_extra hi h hh hp.inj
  have h1 := mom_extra hi h hh hp.reverse.inj
  have h2 := mom_rev hp x
  rw [hs,he,tri_succ] at h0
  rw [hs,he,tri_succ] at h1
  have t := tri_poly A
  have e : A ≤ 2*(A/2)+1 := by omega
  have f : A/2 ≤ A-A/2 := by omega
  constructor <;> nlinarith [Nat.mul_le_mul_left A e,Nat.mul_le_mul_left A f]

lemma room_max_spacing (hs : s.card=A+1) (hp : 0<A)
    (hx : ∀ i ∈ s, 0 < x i) (h : Spacing s x A a A)
    (hbig : ¬ ∀ i ∈ s, x i=1) :
    ∃ p, Places s p (A+1) ∧ Room s x p A (A*A) := by
  by_cases hb : ∀ i ∈ s, 2 ≤ x i
  · obtain ⟨p,hp'⟩ := exists_places s
    rw [hs] at hp'
    refine ⟨p,hp',room_of_bounds hp' ?_⟩
    intro q hq
    have H := mom_ge hq.inj hb
    rw [hs,tri_succ] at H
    nlinarith [tri_poly A]
  · push Not at hb hbig
    obtain ⟨i,hi,hi'⟩ := hb
    obtain ⟨j,hj,hj'⟩ := hbig
    have e := (h.flat i hi).trans (h.flat j hj).symm
    have lt : x i < x j := by have := hx j hj; omega
    have hxj := e.add_le_of_lt lt
    obtain ⟨q,hq,eq⟩ := rank_prescribed hj (m:=A/2) (by omega)
    rw [hs] at hq
    exact ⟨q,hq,room_middle hj hs hx (by have := hx i hi; omega) hq eq⟩

lemma cap_compat {t D : ℕ} (ht : t ≤ A) (hd : 2*D ≤ A) :
    max t D * A ≤ tri (A+1) + tri t := by
  rcases le_total t D with h|h
  · rw [max_eq_right h,tri_succ]
    nlinarith [tri_poly A,Nat.mul_le_mul_right A hd]
  · rw [max_eq_left h]; exact cap_one ht

lemma half_cap {t L : ℕ} (ht : 2*t ≤ A) (hl : 2*L ≤ A) :
    2 * (max t L * A) ≤ A*A := by
  have h : 2*max t L ≤ A := by omega
  nlinarith [Nat.mul_le_mul_right A h]

lemma third_cap {t L : ℕ} (ht : 2*t ≤ A) (hl : 6*L ≤ A) :
    4 * (max t L * A) ≤ A*A+2*A+4*(tri t * 2) := by
  rcases le_total t L with h|h
  · rw [max_eq_right h]
    nlinarith [Nat.mul_le_mul_right A hl]
  · rw [max_eq_left h]
    obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le ht
    rw [hr]
    nlinarith [tri_poly t]

end
end Xu
