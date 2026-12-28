import Growth.Energy
/-! Ratio set expansion for a set stable under multiplication by H. -/
namespace Growth
open Finset
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {H A : Finset (ZMod p)}

private def Ratio (A H : Finset (ZMod p)) (r : ZMod p) : Prop :=
  ∃ x ∈ A, ∃ y ∈ A, ∃ u ∈ H, ∃ v ∈ H, u ≠ v ∧ x-y = r*(u-v)

private theorem escape {P : ZMod p → Prop} {z : ZMod p} (hz : z ≠ 0) (h0 : P 0)
    (hn : ¬ ∀ r, P r) : ∃ r, P r ∧ ¬ P (r+z) := by
  by_contra! h
  have ht (m : ℕ) : P ((m : ZMod p)*z) := by
    induction m with
    | zero => simpa using h0
    | succ m ih =>
      rw [Nat.cast_succ, add_mul, one_mul]
      exact h _ ih
  apply hn
  intro x
  have := ht (x/z).val
  rwa [ZMod.natCast_zmod_val, div_mul_cancel₀ x hz] at this

private theorem off_ratio {r : ZMod p} (hr : ¬ Ratio A H r) :
    Set.InjOn (lin r) ↑(A ×ˢ H) := by
  rintro ⟨a,u⟩ hau ⟨b,v⟩ hbv he
  obtain ⟨ha,hu⟩ := mem_product.mp hau
  obtain ⟨hb,hv⟩ := mem_product.mp hbv
  change a+r*u = b+r*v at he
  by_cases h : u = v
  · subst v
    exact Prod.ext (add_right_cancel he) rfl
  · exact False.elim (hr ⟨b,hb,a,ha,u,hu,v,hv,h,by linear_combination -he⟩)

private theorem into_triples (hst : Stable H A) {r z : ZMod p}
    (hr : Ratio A H r) (hz : z = 0 ∨ z ∈ A) :
    ((A ×ˢ H).image (lin (r+z))).card ≤ ((3:ℕ) • A - (3:ℕ) • A).card := by
  obtain ⟨x,hx,y,hy,u,hu,v,hv,hne,hxy⟩ := hr
  apply card_le_card_of_injOn (fun t => (u-v)*t) _ (fun _ _ _ _ h =>
    mul_left_cancel₀ (sub_ne_zero.mpr hne) h)
  intro t ht
  obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp ht
  obtain ⟨ha,hb⟩ := mem_product.mp hab
  obtain ⟨c,hc,d,hd,hcd⟩ :
      ∃ c ∈ A, ∃ d ∈ A, c-d = z*(u-v)*b := by
    rcases hz with hz|hz
    · exact ⟨x,hx,x,hx,by rw [hz]; ring⟩
    · exact ⟨z*u*b,hst _ (hst _ hz _ hu) _ hb,z*v*b,hst _ (hst _ hz _ hv) _ hb,by ring⟩
  change (u-v)*(a+(r+z)*b) ∈ (3:ℕ) • A - (3:ℕ) • A
  rw [three_nsmul, show (u-v)*(a+(r+z)*b) =
      a*u+(x*b+c) - (a*v+(y*b+d)) by linear_combination -b*hxy - hcd]
  exact sub_mem_sub
    (add_mem_add (hst _ ha _ hu) (add_mem_add (hst _ hx _ hb) hc))
    (add_mem_add (hst _ ha _ hv) (add_mem_add (hst _ hy _ hb) hd))

theorem triples_large (hst : Stable H A) (ha : 1 < A.card) (hh : 1 < H.card) :
    min p (A.card*H.card) ≤ 2*((3:ℕ) • A - (3:ℕ) • A).card := by
  by_cases h : ∀ r, Ratio A H r
  · obtain ⟨r,hr⟩ := good_direction (A ×ˢ H) (by rw [card_product]; positivity)
    rw [card_product] at hr
    have hi := into_triples hst (h r) (Or.inl (rfl : (0:ZMod p) = 0))
    rw [add_zero] at hi
    exact hr.trans (Nat.mul_le_mul_left _ hi)
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp ha
  obtain ⟨u,hu,v,hv,huv⟩ := one_lt_card.mp hh
  obtain ⟨z,hz,hz0⟩ : ∃ z ∈ A, z ≠ 0 := by
    by_cases h0 : x = 0
    · exact ⟨y,hy,fun he => hxy (h0.trans he.symm)⟩
    · exact ⟨x,hx,h0⟩
  have h0 : Ratio A H 0 := ⟨x,hx,x,hx,u,hu,v,hv,huv,by simp⟩
  obtain ⟨r,hr,hout⟩ := escape hz0 h0 h
  have hi := into_triples hst hr (Or.inr hz)
  rw [card_image_of_injOn (off_ratio hout),card_product] at hi
  omega

end Growth
