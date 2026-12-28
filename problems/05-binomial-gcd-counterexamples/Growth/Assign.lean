import Growth.Blocks
import Growth.PowerCosets

/-! Moving the full and empty blocks independently. -/
namespace Growth
open Finset
open scoped Pointwise
variable {p q Q D c : ℕ} {H : Finset (ZMod p)} {ds es : List ℕ}

/-- Separate the variables with dᵢ=Q and dᵢ=0. The other terms are held fixed,
and their two sums are recorded in a and b. -/
private theorem lift_two [Fact p.Prime] (hQ : 0 < Q)
    (hq : (q:ZMod p) ≠ 0) (hQ' : (Q:ZMod p) ≠ 0)
    (horb : ∀ x ∈ H, ∃ t : ℕ, x = ((q:ZMod p)^D)^t)
    (hl : ds.length = es.length) :
    ∃ (us vs : List (ZMod p)) (a b : ZMod p),
      us.length = ds.count Q ∧ vs.length = ds.count 0 ∧
      (∀ u ∈ us, u ≠ 0) ∧ (∀ v ∈ vs, v ≠ 0) ∧
      ∀ x ∈ sums H us, ∀ y ∈ sums H vs, ∃ fs : List ℕ, Move D es fs ∧
        (dot q ds fs : ZMod p) = a+x ∧ (dot q (comp Q ds) fs : ZMod p) = b+y := by
  induction ds generalizing es with
  | nil =>
    cases es with
    | cons => simp at hl
    | nil =>
      refine ⟨[],[],0,0,rfl,rfl,by simp,by simp,?_⟩
      intro x hx y hy
      rw [show x = 0 from mem_zero.mp hx,show y = 0 from mem_zero.mp hy]
      exact ⟨[],.nil,by simp [dot],by simp [dot]⟩
  | cons d ds ih =>
    cases es with
    | nil => simp at hl
    | cons e es =>
      obtain ⟨us,vs,a,b,hnu,hnv,hzu,hzv,ih'⟩ := ih (Nat.succ.inj hl)
      let z := (Q:ZMod p)*(q:ZMod p)^e
      have hz : z ≠ 0 := mul_ne_zero hQ' (pow_ne_zero _ hq)
      have hs {ls : List (ZMod p)} {x : ZMod p} (hx : x ∈ sums H (z::ls)) :
          ∃ t : ℕ, ∃ r ∈ sums H ls, x = (Q:ZMod p)*(q:ZMod p)^(e+D*t) + r := by
        obtain ⟨u,hu,r,hr,rfl⟩ := mem_add.mp hx
        obtain ⟨w,hw,rfl⟩ := mem_image.mp hu
        obtain ⟨t,rfl⟩ := horb w hw
        exact ⟨t,r,hr,by unfold z; rw [pow_add,pow_mul,mul_assoc]⟩
      by_cases hfull : d = Q
      · subst d
        refine ⟨z::us,vs,a,b,by simp [hnu],by simp [hQ.ne',hnv],?_,hzv,?_⟩
        · exact List.forall_mem_cons.mpr ⟨hz,hzu⟩
        intro x hx y hy
        obtain ⟨t,r,hr,rfl⟩ := hs hx
        obtain ⟨fs,hfs,heq,heq'⟩ := ih' r hr y hy
        refine ⟨(e+D*t)::fs,.cons ⟨t,rfl⟩ hfs,?_,?_⟩
        · rw [dot,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,heq]; ring
        · simp [comp_cons,dot,heq']
      by_cases hzero : d = 0
      · subst d
        refine ⟨us,z::vs,a,b,by simp [hfull,hnu],by simp [hnv],hzu,?_,?_⟩
        · exact List.forall_mem_cons.mpr ⟨hz,hzv⟩
        intro x hx y hy
        obtain ⟨t,r,hr,rfl⟩ := hs hy
        obtain ⟨fs,hfs,heq,heq'⟩ := ih' x hx r hr
        refine ⟨(e+D*t)::fs,.cons ⟨t,rfl⟩ hfs,?_,?_⟩
        · simp [dot,heq]
        · rw [comp_cons,Nat.sub_zero,dot,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,heq']; ring
      refine ⟨us,vs,↑(d*q^e)+a,↑((Q-d)*q^e)+b,by simp [hfull,hnu],
        by simp [hzero,hnv],hzu,hzv,?_⟩
      intro x hx y hy
      obtain ⟨fs,hfs,heq,heq'⟩ := ih' x hx y hy
      refine ⟨e::fs,.cons ⟨0,by simp⟩ hfs,?_,?_⟩
      · rw [dot,Nat.cast_add,heq,add_assoc]
      · rw [comp_cons,dot,Nat.cast_add,heq',add_assoc]

/-- One balanced template acquires a common prime divisor. -/
theorem fix_balanced {T : ℕ} (hq : 1 < q) (hD : 0 < D) (hc : c ≤ q)
    (hl : ds.length = es.length) (hv : valid (q^T) ds) (hb : balanced (q^T) ds) :
    ∃ (fs : List ℕ) (m : ℕ), Move D es fs ∧ m.Prime ∧ ¬ m ∣ q ∧
      m ∣ row q (q^T) fs ∧ m ∣ c + dot q ds fs := by
  obtain ⟨p,hp,hpq,H,horb,hcov⟩ := power_prime hq hD
  letI : Fact p.Prime := ⟨hp⟩
  have hq' : (q:ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ p).mp hpq
  have hQ' : (↑(q^T):ZMod p) ≠ 0 := by rw [Nat.cast_pow]; exact pow_ne_zero _ hq'
  obtain ⟨us,vs,a,b,hnu,hnv,hzu,hzv,hlift⟩ :=
    lift_two (show 0 < q^T by positivity) hq' hQ' horb hl
  obtain ⟨fs,hfs,hx,hy⟩ := hlift _ (hcov us hzu (hnu.symm ▸ hb.1) (-(c:ZMod p)-a))
    _ (hcov vs hzv (hnv.symm ▸ hb.2) (-(↑(q-c):ZMod p)-b))
  have hd₁ : p ∣ c + dot q ds fs := by
    apply (ZMod.natCast_eq_zero_iff _ p).mp
    rw [Nat.cast_add,hx]; ring
  have hd₂ : p ∣ q-c + dot q (comp (q^T) ds) fs := by
    apply (ZMod.natCast_eq_zero_iff _ p).mp
    rw [Nat.cast_add,hy]; ring
  refine ⟨fs,p,hfs,hp,hpq,?_,hd₁⟩
  rw [row_split hc hv (hl.trans hfs.length_eq)]
  exact Nat.dvd_add hd₁ hd₂

end Growth
