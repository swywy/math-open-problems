import Xu.Bounds

/-!
# Unrestricted positions when the two rows are congruence-compatible
-/
namespace Xu
open Finset
noncomputable section
variable {α β : Type*} {s : Finset α} {t : Finset β}
  {x : α → ℕ} {y : β → ℕ} {A B a D : ℕ}

def Exact (s : Finset α) (t : Finset β) (x : α → ℕ) (y : β → ℕ) : Prop :=
  ∃ p q, Places s p (mass t y+1) ∧ Places t q (mass s x+1) ∧ mom s x p = mom t y q

def Offset (s : Finset α) (t : Finset β) (x : α → ℕ) (y : β → ℕ) : Prop :=
  ∃ i ∈ s, ∃ l p q, 0 < l ∧ l + t.card + x i + 1 ≤ mass s x + 1 ∧
    Places s p (mass t y+1) ∧ p i = mass t y ∧
    Places t q (mass s x+1) ∧ (∀ j ∈ t, l ≤ q j) ∧
    mom t y q = mom s x p + l*(x i+2)

/-- The congruence test works even if G=A. Only in this last case
do we need to put a specified entry near the middle. -/
lemma congruent_case (ha : 0 < A) (hs : s.card=A+1) (hm : mass t y=A)
    (hx : ∀ i ∈ s, 0 < x i) (hy : ∀ j ∈ t, 0 < y j)
    (hbig : ¬ ∀ i ∈ s, x i = 1)
    (sp : Spacing s x A a D)
    (compat : ∀ d, d ∣ D → (∀ j ∈ t, d ∣ y j) → d ∣ tri (A+1)*a) :
    Exact s t x y := by
  let K := max t.card D
  have hd := sp.pos ha
  have hdc := sp.dvd
  have hdle := Nat.le_of_dvd ha hdc
  have ht := card_le_mass hy
  rw [hm] at ht
  obtain ⟨q,hq,eq⟩ := padded t y hd (le_max_right t.card D) (le_max_left _ _) compat
  have aux : ∃ p, Places s p (A+1) ∧ mom t y q ≡ mom s x p [MOD A] ∧
      mom t y q ≤ mom s x p ∧
      mom s x p + K*A ≤ mom t y q + mass s x * A := by
    by_cases h : D=A
    · subst D
      obtain ⟨p,hp,hr⟩ := room_max_spacing hs ha hx sp hbig
      have flat := flat_mom (hp.mono (Subset.refl _) hs.ge) sp.flat
      rw [hs] at flat
      have bound := mom_le hq y
      rw [hm,max_eq_right ht] at bound
      dsimp [K]
      rw [max_eq_right ht]
      refine ⟨p,hp,eq.trans flat.symm,le_trans bound hr.1,?_⟩
      have := hr.2
      nlinarith
    · have hDA : 2*D ≤ A := by
        obtain ⟨k,hk⟩ := hdc
        have h2 : 2 ≤ k := by
          by_contra! hlt
          rcases (show k=0 ∨ k=1 by omega) with rfl|rfl <;> simp_all
        nlinarith
      have len : A / D < s.card := by have := Nat.div_le_self A D; omega
      obtain ⟨p,hp,ep⟩ := sp.arrange ha len (c:=0) (b:=mom t y q)
        (by rw [zero_add,hs]; exact eq.symm)
      rw [zero_add] at ep
      rw [hs] at hp
      have room := room_one hp hs hx
      have hc := cap_compat ht hDA
      have h1 := mom_ge (m:=1) hq.inj hy
      have h2 := mom_cap (m:=1) hq hy
      rw [hm] at h2
      refine ⟨p,hp,ep.symm,?_,?_⟩
      · nlinarith [room.1]
      · dsimp [K]; nlinarith [room.2]
  obtain ⟨p,hp,eq',lo,hi⟩ := aux
  obtain ⟨q',hq',_,e⟩ := slide hm ha hq eq' (L:=0) (by simpa) hi
  exact ⟨p,q',hm.symm ▸ hp,hq',e.symm⟩

/-- A failed congruence forces odd weights on X, even weights on Y,
and a full power of two in the common divisor. -/
lemma obstruction (sp : Spacing s x A a D)
    (hn : ¬ ∀ d, d ∣ D → (∀ j ∈ t, d ∣ y j) → d ∣ tri (A+1)*a) :
    ∃ d, d ∣ D ∧ 2 ∣ d ∧ (∀ k, A=d*k → k%2=1) ∧
      (∀ i ∈ s, x i%2=1) ∧ (∀ j ∈ t, 2 ∣ y j) := by
  push Not at hn
  obtain ⟨d,hd,hy,hn⟩ := hn
  have hda := dvd_trans hd sp.dvd
  obtain ⟨k,hk⟩ := hda
  have h2 : 2*tri (A+1)=A*(A+1) := by rw [tri_succ]; nlinarith [tri_poly A]
  have ha2 : ¬ 2 ∣ a := by
    rintro ⟨v,hv⟩
    apply hn
    refine ⟨k*(A+1)*v,?_⟩
    rw [hv,show tri (A+1)*(2*v) = (2*tri (A+1))*v by ring,h2]
    rw [hk]; ring
  have hk2 : ∀ r, A=d*r → r%2=1 := by
    intro r hr
    by_contra hn'
    obtain ⟨v,hv⟩ := (by omega : 2 ∣ r)
    apply hn
    refine ⟨v*(A+1)*a,?_⟩
    have eq : tri (A+1)=d*v*(A+1) := by
      have hf : A=d*(2*v) := hr.trans (congrArg (d*·) hv)
      nlinarith [congrArg (fun x => x*(A+1)) hf]
    rw [eq]; ring
  have hA : A%2=0 := by
    by_contra! ne
    obtain ⟨v,hv⟩ := (by omega : 2 ∣ (A+1))
    apply hn
    refine ⟨k*v*a,?_⟩
    have e : tri (A+1)=A*v := by nlinarith [congrArg (A*·) hv]
    rw [e,hk]; ring
  have d2 : 2 ∣ d := by
    rw [hk,Nat.mul_mod,hk2 k hk] at hA
    simp at hA
    omega
  refine ⟨d,hd,d2,hk2,?_,fun j hj => dvd_trans d2 (hy j hj)⟩
  intro i hi
  have h : x i ≡ a [MOD 2] := (sp.flat i hi).of_dvd (dvd_trans d2 hd)
  unfold Nat.ModEq at h
  omega
end
end Xu
