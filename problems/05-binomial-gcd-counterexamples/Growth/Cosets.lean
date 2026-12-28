import Growth.Doubling
/-! Mixed coset sums cover a prime field. -/
namespace Growth
open Finset
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {H A B : Finset (ZMod p)}

/-- All sums of independently chosen elements of the translates x H. -/
def sums (H : Finset (ZMod p)) : List (ZMod p) → Finset (ZMod p)
  | [] => 0
  | x::xs => H.image (x * ·) + sums H xs

theorem sums_append (H : Finset (ZMod p)) (xs ys : List (ZMod p)) :
    sums H (xs++ys) = sums H xs + sums H ys := by
  induction xs with
  | nil => simp [sums]
  | cons x xs ih => simp only [List.cons_append, sums, ih, add_assoc]

omit [Fact p.Prime] in
theorem sums_nonempty (hH : H.Nonempty) (xs : List (ZMod p)) :
    (sums H xs).Nonempty := by
  induction xs with
  | nil => exact ⟨0,mem_zero.mpr rfl⟩
  | cons x xs ih => exact (hH.image _).add ih

omit [Fact p.Prime] in
theorem sums_stable (hH : Stable H H) (xs : List (ZMod p)) :
    Stable H (sums H xs) := by
  induction xs with
  | nil =>
    intro x hx r _
    rw [show x = 0 from mem_zero.mp hx, zero_mul]
    exact mem_zero.mpr rfl
  | cons x xs ih =>
    intro a ha r hr
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_add.mp ha
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hu
    rw [add_mul, mul_assoc]
    exact add_mem_add (mem_image_of_mem _ (hH _ hb r hr)) (ih _ hv r hr)

omit [Fact p.Prime] in
private theorem split_list {xs : List (ZMod p)} (hn : ∀ x ∈ xs, x ≠ 0)
    {i : ℕ} (hs : 2^(i+1) ≤ xs.length) :
    ∃ ys zs, xs = ys ++ zs ∧ (∀ y ∈ ys, y ≠ 0) ∧ (∀ z ∈ zs, z ≠ 0) ∧
      2^i ≤ ys.length ∧ 2^i ≤ zs.length := by
  rw [pow_succ] at hs
  exact ⟨xs.take (2^i),xs.drop (2^i),(List.take_append_drop ..).symm,
    fun _ hy => hn _ (List.mem_of_mem_take hy),
    fun _ hz => hn _ (List.mem_of_mem_drop hz), by rw [List.length_take]; omega,
    by rw [List.length_drop]; omega⟩

private theorem sums_large (hp : 2^30 < p) (hH : Stable H H) (he : H.Nonempty)
    (hh : p^14 ≤ H.card^30) (i : ℕ) (hi : i ≤ 10) {xs : List (ZMod p)}
    (hn : ∀ x ∈ xs, x ≠ 0) (hs : 2^i ≤ xs.length) :
    p^(14+i) ≤ (sums H xs).card^30 := by
  induction i generalizing xs with
  | zero =>
    cases xs with
    | nil => simp at hs
    | cons x xs =>
      obtain ⟨t,ht⟩ := sums_nonempty he xs
      have hx := hn x (List.mem_cons_self ..)
      apply hh.trans
      apply Nat.pow_le_pow_left
      apply card_le_card_of_injOn (fun r => x*r + t)
      · exact fun _ hr => add_mem_add (mem_image_of_mem _ hr) ht
      · exact fun _ _ _ _ h => mul_left_cancel₀ hx (add_right_cancel h)
  | succ i ih =>
    obtain ⟨ys,zs,rfl,hny,hnz,hsy,hsz⟩ := split_list hn hs
    rw [sums_append]
    exact sum_growth hp hh (sums_stable hH ys) (j := 14+i) (by omega) (by omega : 14+i ≤ 23)
      (ih (by omega) hny hsy) (ih (by omega) hnz hsz)

private theorem sums_half (hp : 2^30 < p) (hH : Stable H H) (he : H.Nonempty)
    (hh : p^14 ≤ H.card^30) {xs : List (ZMod p)}
    (hn : ∀ x ∈ xs, x ≠ 0) (hs : 2^11 ≤ xs.length) :
    p < 2*(sums H xs).card := by
  obtain ⟨ys,zs,rfl,hny,hnz,hsy,hsz⟩ := split_list (i := 10) hn hs
  rw [sums_append]
  exact half_bound hh (sums_stable hH zs)
    (sums_large hp hH he hh 10 le_rfl hny hsy) (sums_large hp hH he hh 10 le_rfl hnz hsz)

private theorem full_of_half (ha : p < 2*A.card) (hb : p < 2*B.card) (x : ZMod p) :
    x ∈ A+B := by
  by_contra h
  have hd : Disjoint A (B.image (x - ·)) := by
    apply disjoint_left.mpr
    intro y hy hy'
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy'
    exact h (mem_add.mpr ⟨_,hy,z,hz,sub_add_cancel x z⟩)
  have hc := (A ∪ B.image (x - ·)).card_le_univ
  rw [ZMod.card, card_union_of_disjoint hd, card_image_of_injective B sub_right_injective] at hc
  omega

/-- Any 4096 (or more) nonzero multiplicative translates of H have full sum. -/
theorem mixed_cosets (hp : 2^30 < p) (hH : Stable H H) (he : H.Nonempty)
    (hh : p^7 ≤ H.card^15) {xs : List (ZMod p)}
    (hn : ∀ x ∈ xs, x ≠ 0) (hs : 4096 ≤ xs.length) (x : ZMod p) :
    x ∈ sums H xs := by
  have h1 := Nat.pow_le_pow_left hh 2
  rw [← pow_mul, ← pow_mul] at h1
  obtain ⟨ys,zs,rfl,hny,hnz,hsy,hsz⟩ := split_list (i := 11) hn hs
  rw [sums_append]
  exact full_of_half (sums_half hp hH he h1 hny hsy) (sums_half hp hH he h1 hnz hsz) x
end Growth
