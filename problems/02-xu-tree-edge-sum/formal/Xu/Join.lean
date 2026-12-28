import Xu.Spacing

/-!
# Sliding and joining blocks of positions
-/
namespace Xu
open Finset
noncomputable section
variable {α β : Type*} {s u : Finset α} {t : Finset β}
  {x p r : α → ℕ} {y q : β → ℕ} {A B L M N K : ℕ}

/-- Move an entire block by an integral number of positions. -/
lemma slide (hy : mass t y = A) (ha : 0 < A) (hq : Places t q (M+1))
    (he : mom t y q ≡ N [MOD A])
    (hlo : mom t y q + L * A ≤ N) (hhi : N + M * A ≤ mom t y q + B * A) :
    ∃ q', Places t q' (B+1) ∧ (∀ j ∈ t, q j + L ≤ q' j) ∧ mom t y q' = N := by
  obtain ⟨d,hd⟩ := (Nat.modEq_iff_exists_eq_add (by omega : mom t y q ≤ N)).mp he
  have hld : L ≤ d := by
    by_contra! h
    have := Nat.mul_lt_mul_of_pos_right h ha
    nlinarith
  have hdb : M + d ≤ B := by
    by_contra! h
    have := Nat.mul_lt_mul_of_pos_right h ha
    nlinarith
  refine ⟨fun j => q j + d, (hq.add d).mono (Subset.refl _) (by omega),
    fun j _ => Nat.add_le_add_left hld _,?_⟩
  rw [mom_add,hy,mul_comm d,← hd]

lemma mom_pos_of_two (hw : ∀ i ∈ s, 0 < x i) (hs : 2 ≤ s.card)
    (hp : Set.InjOn p ↑s) : 0 < mom s x p := by
  have h := mom_ge (m:=1) hp hw
  have := tri_poly s.card
  nlinarith

/-- Suppress the entries placed at position zero. -/
lemma drop_zero (s : Finset α) (x p : α → ℕ) (hp : Set.InjOn p ↑s) :
    ∃ u ⊆ s, s.card ≤ u.card + 1 ∧ (∀ i ∈ u, 0 < p i) ∧
      mom u x p = mom s x p := by
  classical
  by_cases h : ∃ i ∈ s, p i=0
  · obtain ⟨i,hi,hi0⟩ := h
    refine ⟨s.erase i,erase_subset _ _,(card_erase_add_one hi).ge,?_,?_⟩
    · intro j hj
      obtain ⟨hne,hs⟩ := mem_erase.mp hj
      exact Nat.pos_of_ne_zero fun e => hne (hp hs hi (e.trans hi0.symm))
    · rw [mom_peel hi x p,hi0,zero_mul,add_zero]
  · exact ⟨s,Subset.refl _,by omega,fun i hi => Nat.pos_of_ne_zero fun e => h ⟨i,hi,e⟩,rfl⟩

/-- Positive weights are the only entries assigned here.
One slot is left free at the start of the second row. -/
def Balanced (s : Finset α) (t : Finset β) (x : α → ℕ) (y : β → ℕ) : Prop :=
  ∃ p q, Places s p (mass t y + 1) ∧ Places t q (mass s x + 1) ∧
    (∀ j ∈ t, 0 < q j) ∧ mom s x p = mom t y q

lemma mass_split [DecidableEq α] (hu : u ⊆ s) (x : α → ℕ) :
    mass s x = mass (s \ u) x + mass u x :=
  (sum_sdiff hu).symm

lemma mom_split [DecidableEq α] (hu : u ⊆ s) (x p : α → ℕ) :
    mom s x p = mom (s \ u) x p + mom u x p :=
  (sum_sdiff hu).symm

lemma separate_left [DecidableEq α] (hu : u ⊆ s)
    (hp : Places (s \ u) p (A+1)) (hr : Places u r (K+1)) (hr0 : ∀ i ∈ u, 0 < r i)
    (x : α → ℕ) :
    ∃ p', Places s p' (A+K+1) ∧
      mom s x p' = mom (s \ u) x p + (mom u x r + A * mass u x) := by
  let p' (i : α) := if i ∈ u then r i + A else p i
  have a (i : α) (hi : i ∈ s \ u) : p' i = p i := if_neg (mem_sdiff.mp hi).2
  have b (i : α) (hi : i ∈ u) : p' i = r i + A := if_pos hi
  have strict (i : α) (hi : i ∈ s \ u) (j : α) (hj : j ∈ u) : p' i < p' j := by
    rw [a i hi,b j hj]
    have := hp.lt i hi
    have := hr0 j hj
    omega
  refine ⟨p',⟨?_,?_⟩,?_⟩
  · intro i hi
    by_cases h : i ∈ u
    · rw [b i h]
      have := hr.lt i h
      omega
    · have hs := mem_sdiff.mpr ⟨hi,h⟩
      rw [a i hs]
      have := hp.lt i hs
      omega
  · intro i hi j hj e
    by_cases h : i ∈ u <;> by_cases g : j ∈ u
    · rw [b i h,b j g] at e
      exact hr.inj h g (Nat.add_right_cancel e)
    · exact ((strict j (mem_sdiff.mpr ⟨hj,g⟩) i h).ne e.symm).elim
    · exact ((strict i (mem_sdiff.mpr ⟨hi,h⟩) j g).ne e).elim
    · have hs := mem_sdiff.mpr ⟨hi,h⟩
      have gs := mem_sdiff.mpr ⟨hj,g⟩
      rw [a i hs,a j gs] at e
      exact hp.inj hs gs e
  · rw [mom_split hu,mom_congr a,mom_congr b,mom_add]

lemma separate_right [DecidableEq β] {j : β} (hj : j ∈ t)
    (hq : Places (t.erase j) q (B+1)) (hq0 : ∀ i ∈ t.erase j, 0 < q i)
    (hl : 0 < L) (hk : L ≤ K) (y : β → ℕ) :
    ∃ q', Places t q' (B+K+1) ∧ (∀ i ∈ t, 0 < q' i) ∧
      mom t y q' = (mom (t.erase j) y q + K * mass (t.erase j) y) + L*y j := by
  let q' (i : β) := if i=j then L else q i + K
  have a (i : β) (hi : i ∈ t.erase j) : q' i = q i + K := if_neg (mem_erase.mp hi).1
  have b : q' j=L := if_pos rfl
  have hgt (i : β) (hi : i ∈ t.erase j) : K < q' i := by
    rw [a i hi]
    have := hq0 i hi
    omega
  refine ⟨q',⟨?_,?_⟩,?_,?_⟩
  · intro i hi
    by_cases h : i=j
    · subst i; omega
    · have he := mem_erase.mpr ⟨h,hi⟩
      rw [a i he]
      have := hq.lt i he
      omega
  · intro i hi k hk' e
    by_cases h : i=j <;> by_cases g : k=j
    · exact h.trans g.symm
    · subst i; have := hgt k (mem_erase.mpr ⟨g,hk'⟩); omega
    · subst k; have := hgt i (mem_erase.mpr ⟨h,hi⟩); omega
    · have hi' := mem_erase.mpr ⟨h,hi⟩
      have hk'' := mem_erase.mpr ⟨g,hk'⟩
      rw [a i hi',a k hk''] at e
      exact hq.inj hi' hk'' (Nat.add_right_cancel e)
  · intro i hi
    by_cases h : i=j
    · subst i; omega
    · have := hgt i (mem_erase.mpr ⟨h,hi⟩); omega
  · rw [mom_peel hj,mom_congr a,mom_add,b]

lemma join_blocks [DecidableEq α] [DecidableEq β] {j : β} (hj : j ∈ t)
    (hu : u ⊆ s) (hx : ∀ i ∈ s, 0 < x i) (hy : 0 < y j)
    (hn : u.Nonempty) (hr : Places u r (y j+1)) (hr0 : ∀ i ∈ u, 0 < r i)
    (hd : y j ∣ mom u x r)
    (prev : Balanced (s \ u) (t.erase j) x y) : Balanced s t x y := by
  obtain ⟨p,q,hp,hq,hq0,eq⟩ := prev
  obtain ⟨l,he⟩ := hd
  have hl : 0 < l := by
    have hm : 0 < mom u x r :=
      sum_pos (fun i hi => Nat.mul_pos (hr0 i hi) (hx i (hu hi))) hn
    rw [he] at hm
    exact Nat.pos_of_mul_pos_left hm
  have hk : l ≤ mass u x := by
    apply Nat.le_of_mul_le_mul_left _ hy
    rw [← he]
    exact mom_le hr x
  obtain ⟨p',hp',ep⟩ := separate_left hu hp hr hr0 x
  obtain ⟨q',hq',hq0',eq'⟩ := separate_right hj hq hq0 hl hk y
  refine ⟨p',q',?_,?_,hq0',?_⟩
  · rw [mass_peel hj]; exact hp'
  · rw [mass_split hu]; exact hq'
  · rw [ep,eq',he,eq]; ring

end
end Xu
