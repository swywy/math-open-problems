import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Int.GCD
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Positions and moments

All positions start at zero. `Places s p n` permits empty slots among
`0,...,n-1`, and makes no assertion about p outside s.
-/

namespace Xu
open Finset
variable {α β : Type*} {s t : Finset α} {p q w : α → ℕ} {m n : ℕ}
noncomputable section

def tri (n : ℕ) := ∑ i ∈ range n, i

theorem tri_zero : tri 0 = 0 := by simp [tri]

theorem tri_succ (n : ℕ) : tri (n+1) = tri n + n :=
  Finset.sum_range_succ _ _

theorem tri_twice (n : ℕ) : 2 * tri n = n * (n-1) := by
  rw [mul_comm, tri, Finset.sum_range_id_mul_two]

theorem tri_poly (n : ℕ) : 2 * tri n + n = n * n := by
  rw [tri_twice]
  cases n with
  | zero => simp
  | succ n => simp only [Nat.succ_sub_one]; ring

def mass (s : Finset α) (w : α → ℕ) := ∑ i ∈ s, w i

def mom (s : Finset α) (w p : α → ℕ) := ∑ i ∈ s, p i * w i

structure Places (s : Finset α) (p : α → ℕ) (n : ℕ) : Prop where
  lt : ∀ i ∈ s, p i < n
  inj : Set.InjOn p ↑s

lemma Places.le (h : Places s p (n+1)) {i : α} (hi : i ∈ s) : p i ≤ n :=
  Nat.lt_succ_iff.mp (h.lt i hi)

lemma Places.mono (h : Places s p n) (hst : t ⊆ s) (hnm : n ≤ m) :
    Places t p m :=
  ⟨fun i hi => lt_of_lt_of_le (h.lt i (hst hi)) hnm,
    fun _ hi _ hj => h.inj (hst hi) (hst hj)⟩

lemma Places.congr (h : Places s p n) (hp : ∀ i ∈ s, p i = q i) : Places s q n := by
  constructor
  · intro i hi
    rw [← hp i hi]
    exact h.lt i hi
  · intro i hi j hj e
    exact h.inj hi hj ((hp i hi).trans (e.trans (hp j hj).symm))

lemma Places.add (h : Places s p n) (a : ℕ) :
    Places s (fun i => p i + a) (n+a) :=
  ⟨fun i hi => Nat.add_lt_add_right (h.lt i hi) a,
   fun _ hi _ hj e => h.inj hi hj (Nat.add_right_cancel e)⟩

lemma Places.card_le (h : Places s p n) : s.card ≤ n := by
  have e : s.card ≤ (range n).card :=
    card_le_card_of_injOn p (fun i hi => mem_range.mpr (h.lt i hi)) h.inj
  simpa using e

lemma Places.full (h : Places s p s.card) : s.image p = range s.card := by
  apply eq_of_subset_of_card_le
  · intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (h.lt _ hx)
  · rw [card_image_of_injOn h.inj, card_range]

lemma Places.sum (h : Places s p s.card) : (∑ i ∈ s, p i) = tri s.card := by
  unfold tri
  rw [← h.full, sum_image h.inj]

lemma Places.reverse (h : Places s p (n+1)) :
    Places s (fun i => n - p i) (n+1) := by
  constructor
  · intro i hi
    dsimp; omega
  · intro i hi j hj e
    have := h.le hi
    have := h.le hj
    apply h.inj hi hj
    dsimp at e
    omega

lemma exists_places_into (s : Finset α) (u : Finset ℕ) (hc : s.card = u.card) :
    ∃ p : α → ℕ, (∀ i ∈ s, p i ∈ u) ∧ Set.InjOn p ↑s := by
  classical
  let e := Finset.equivOfCardEq hc
  let p (i : α) := if hi : i ∈ s then (e ⟨i,hi⟩).val else 0
  refine ⟨p, ?_, ?_⟩
  · intro i hi
    simp only [p, dif_pos hi]
    exact (e ⟨i,hi⟩).property
  · intro i hi j hj hij
    have hi' : i ∈ s := hi
    have hj' : j ∈ s := hj
    simp only [p, dif_pos hi', dif_pos hj'] at hij
    exact congrArg Subtype.val (e.injective (Subtype.ext hij))

lemma exists_places (s : Finset α) : ∃ p, Places s p s.card := by
  obtain ⟨p,hp,hi⟩ := exists_places_into s (range s.card) (card_range _).symm
  exact ⟨p,fun i hi' => mem_range.mp (hp i hi'),hi⟩

lemma Places.extend (h : Places s p t.card) (hst : s ⊆ t) :
    ∃ q, Places t q t.card ∧ ∀ i ∈ s, q i = p i := by
  classical
  have hi : s.image p ⊆ range t.card := by
    intro x hx
    obtain ⟨i,his,rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (h.lt i his)
  have hc : (t \ s).card = (range t.card \ s.image p).card := by
    rw [card_sdiff_of_subset hst,card_sdiff_of_subset hi,card_image_of_injOn h.inj,card_range]
  obtain ⟨r,hr,hrinj⟩ := exists_places_into _ _ hc
  let q (i : α) := if i ∈ s then p i else r i
  have inS (i : α) (hi : i ∈ s) : q i ∈ s.image p := by
    simpa only [q,if_pos hi] using (mem_image_of_mem p hi)
  have outS (i : α) (hi : i ∈ t) (hs : i ∉ s) : q i ∉ s.image p := by
    simpa only [q,if_neg hs] using (mem_sdiff.mp (hr i (mem_sdiff.mpr ⟨hi,hs⟩))).2
  refine ⟨q,⟨?_,?_⟩,fun i h => if_pos h⟩
  · intro i hit
    by_cases his : i ∈ s
    · exact mem_range.mp (hi (inS i his))
    · simpa only [q,if_neg his] using
        (mem_range.mp (mem_sdiff.mp (hr i (mem_sdiff.mpr ⟨hit,his⟩))).1)
  · intro i hit j hjt e
    by_cases his : i ∈ s <;> by_cases hjs : j ∈ s
    · exact h.inj his hjs (by simpa only [q,if_pos his,if_pos hjs] using e)
    · exact (outS j hjt hjs (e ▸ inS i his)).elim
    · exact (outS i hit his (e.symm ▸ inS j hjs)).elim
    · exact hrinj (mem_sdiff.mpr ⟨hit,his⟩) (mem_sdiff.mpr ⟨hjt,hjs⟩)
        (by simpa only [q,if_neg his,if_neg hjs] using e)

lemma Places.insert_at_end [DecidableEq α] {i : α} (hi : i ∈ s)
    (hp : Places (s.erase i) p (s.erase i).card) :
    ∃ q, Places s q s.card ∧ q i = (s.erase i).card ∧
      ∀ j ∈ s.erase i, q j = p j := by
  let q (j : α) := if j = i then (s.erase i).card else p j
  have hc := card_erase_add_one hi
  have aux (j : α) (hj : j ∈ s) (hn : j ≠ i) :
      q j = p j ∧ q j < (s.erase i).card := by
    rw [show q j = p j from if_neg hn]
    exact ⟨rfl,hp.lt j (mem_erase.mpr ⟨hn,hj⟩)⟩
  have qi : q i = (s.erase i).card := if_pos rfl
  refine ⟨q,⟨?_,?_⟩,qi,fun j hj => if_neg (mem_erase.mp hj).1⟩
  · intro j hj
    by_cases e : j=i
    · subst j; omega
    · have := (aux j hj e).2; omega
  · intro j hj k hk e
    by_cases ej : j=i <;> by_cases ek : k=i
    · exact ej.trans ek.symm
    · subst j; have := (aux k hk ek).2; omega
    · subst k; have := (aux j hj ej).2; omega
    · exact hp.inj (mem_erase.mpr ⟨ej,hj⟩) (mem_erase.mpr ⟨ek,hk⟩)
        ((aux j hj ej).1.symm.trans (e.trans (aux k hk ek).1))

lemma mass_ge (h : ∀ i ∈ s, m ≤ w i) : s.card * m ≤ mass s w := by
  simpa [mass] using (sum_le_sum h)

lemma card_le_mass (h : ∀ i ∈ s, 0 < w i) : s.card ≤ mass s w := by
  simpa using mass_ge (m:=1) h

lemma mom_congr (h : ∀ i ∈ s, p i = q i) : mom s w p = mom s w q :=
  sum_congr rfl (fun i hi => congrArg (· * w i) (h i hi))

lemma mom_add (s : Finset α) (w p : α → ℕ) (r : ℕ) :
    mom s w (fun i => p i + r) = mom s w p + r * mass s w := by
  simp only [mom,mass,add_mul,sum_add_distrib,mul_sum]

lemma mom_rev (h : Places s p (n+1)) (w : α → ℕ) :
    mom s w p + mom s w (fun i => n - p i) = n * mass s w := by
  rw [mom,mom,mass,← sum_add_distrib,mul_sum]
  exact sum_congr rfl fun i hi => by rw [← add_mul,Nat.add_sub_of_le (h.le hi)]

lemma mom_le (h : Places s p (n+1)) (w : α → ℕ) : mom s w p ≤ n * mass s w :=
  Nat.le.intro (mom_rev h w)

lemma sum_positions_min (hi : Set.InjOn p ↑s) : tri s.card ≤ ∑ i ∈ s, p i := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|hs
    · simp [tri]
    obtain ⟨a,ha,hmax⟩ := exists_max_image s p hs
    have hinj : Set.InjOn p ↑(s.erase a) := hi.mono (erase_subset _ _)
    have hlt : Places (s.erase a) p (p a) := by
      refine ⟨?_,hinj⟩
      intro i hii
      obtain ⟨hne,hsi⟩ := mem_erase.mp hii
      exact lt_of_le_of_ne (hmax i hsi) (fun e => hne (hi hsi ha e))
    have recH := ih (s.erase a) (erase_ssubset ha) hinj
    rw [← card_erase_add_one ha,tri_succ,← sum_erase_add _ _ ha]
    exact Nat.add_le_add recH hlt.card_le

lemma mom_ge (hi : Set.InjOn p ↑s) (hw : ∀ i ∈ s, m ≤ w i) :
    tri s.card * m ≤ mom s w p := by
  apply le_trans (Nat.mul_le_mul_right m (sum_positions_min hi))
  rw [sum_mul,mom]
  exact sum_le_sum (fun i h => Nat.mul_le_mul_left _ (hw i h))

lemma mom_cap (hp : Places s p (n+1)) (hw : ∀ i ∈ s, m ≤ w i) :
    mom s w p + tri s.card * m ≤ n * mass s w := by
  rw [← mom_rev hp w]
  exact Nat.add_le_add_left (mom_ge hp.reverse.inj hw) _

end
end Xu
