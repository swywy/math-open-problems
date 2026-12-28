import Xu.Join

/-! The case in which all vertices of X have degree two. -/
namespace Xu
open Finset
noncomputable section
variable {α : Type*} {s : Finset α} {w q : α → ℕ} {A B t i z : ℕ}

lemma cap_one (ht : t ≤ A) : t*A ≤ tri (A+1) + tri t := by
  have h := tri_poly A
  have g := tri_poly t
  rw [tri_succ]
  nlinarith [sq_nonneg ((A:ℤ) - (t:ℤ))]

lemma full_moment_bound (hq : Places s q s.card) (hw : ∀ j ∈ s, 0 < w j)
    (hm : mass s w = A) (ha : 0 < A) :
    mom s w q ≤ tri A ∧ tri (A+1) ≤ mom s w q + (A+1-s.card)*A := by
  have hle := card_le_mass hw
  have hs : s.card ≤ A := hm ▸ hle
  have hc := cap_one hs
  have hmin := mom_ge (m:=1) hq.inj hw
  have hmax := mom_cap (hq.mono (Subset.refl _) (Nat.le_succ _)) (m:=1) hw
  have hpos : 0 < s.card := by
    by_contra! he
    have e := card_eq_zero.mp (by omega : s.card=0)
    rw [e] at hm
    simp [mass] at hm
    omega
  have hmax' := mom_cap (hq.mono (Subset.refl _)
    (show s.card ≤ s.card-1+1 by omega)) (m:=1) hw
  rw [hm] at hmax'
  have e1 : (s.card-1)*A + A = s.card*A := by
    rw [← Nat.succ_mul,show (s.card-1).succ = s.card by omega]
  have e2 : (A+1-s.card)*A+s.card*A=(A+1)*A := by
    rw [← add_mul,Nat.sub_add_cancel (by omega)]
  rw [tri_succ] at hc ⊢
  have := tri_poly A
  constructor <;> nlinarith

lemma shift_to_small_surplus (ha : 0 < A) (ht : t ≤ A)
    (hlo : i ≤ tri A) (hhi : tri (A+1) ≤ i + (A+1-t)*A) :
    ∃ r, 1 ≤ r ∧ t+r ≤ A+1 ∧
      tri (A+1) ≤ i+r*A ∧ i+r*A < tri (A+1)+A := by
  let P (r : ℕ) := tri (A+1) ≤ i+r*A
  have hex : ∃ r, P r := ⟨A+1-t,hhi⟩
  let r := Nat.find hex
  have low : tri (A+1) ≤ i+r*A := Nat.find_spec hex
  have high : r ≤ A+1-t := Nat.find_min' hex hhi
  have e := tri_succ A
  have rp : 0 < r := by
    by_contra! h
    rw [show r=0 by omega,zero_mul] at low
    omega
  have prev : ¬ P (r-1) := Nat.find_min hex (by omega : r-1 < r)
  have er : (r-1)*A + A = r*A := by rw [← Nat.succ_mul,show (r-1).succ = r by omega]
  unfold P at prev
  exact ⟨r,rp,by omega,low,by omega⟩

/-- If the surplus is 2 mod 3, the last weight nonzero mod 3
and all the following positions move right by one. -/
lemma shift_suffix (hq : Places s q B) (hw : mass s w = A)
    (hlo : ∀ j ∈ s, 0 < q j)
    (he : mom s w q = tri (A+1)+z) (hz : z%3=2) :
    ∃ r d, Places s r (B+1) ∧ (∀ j ∈ s, 0 < r j) ∧
      mom s w r = tri (A+1)+(z+d) ∧ d ≤ A ∧ (z+d)%3 ≠ 2 := by
  classical
  let bad := s.filter (fun j => ¬ 3 ∣ w j)
  have hn : bad.Nonempty := by
    by_contra hab
    have hdiv : ∀ j ∈ s, 3 ∣ w j := by
      intro j hj
      by_contra h
      exact hab ⟨j,mem_filter.mpr ⟨hj,h⟩⟩
    have da : 3 ∣ A := hw ▸ dvd_sum hdiv
    have dm : 3 ∣ mom s w q := dvd_sum (fun j hj => dvd_mul_of_dvd_right (hdiv j hj) (q j))
    have dt : 3 ∣ tri (A+1) := by
      have e := tri_poly A
      have dp := dvd_mul_of_dvd_left da A
      rw [tri_succ]
      omega
    omega
  obtain ⟨j,hj,hmax⟩ := exists_max_image bad q hn
  obtain ⟨hjs,hj3⟩ := mem_filter.mp hj
  let tail := s.filter (fun i => q j ≤ q i)
  have hjt : j ∈ tail := mem_filter.mpr ⟨hjs,le_rfl⟩
  have hdiv : 3 ∣ mass (tail.erase j) w := by
    apply dvd_sum
    intro i hi
    obtain ⟨hne,hit⟩ := mem_erase.mp hi
    obtain ⟨his,hji⟩ := mem_filter.mp hit
    by_contra h
    exact hne (hq.inj his hjs (le_antisymm (hmax i (mem_filter.mpr ⟨his,h⟩)) hji))
  have et := mass_peel hjt w
  have hle : mass tail w ≤ A := by
    rw [← hw]
    exact sum_le_sum_of_subset (filter_subset _ _)
  let r (i : α) := if q j ≤ q i then q i+1 else q i
  have hr : Places s r (B+1) := by
    constructor
    · intro i hi
      have := hq.lt i hi
      dsimp [r]; split <;> omega
    · intro i hi k hk e
      apply hq.inj hi hk
      dsimp [r] at e
      split at e <;> split at e <;> omega
  refine ⟨r,mass tail w,hr,?_,?_,hle,by omega⟩
  · intro i hi
    have := hlo i hi
    dsimp [r]; split <;> omega
  · rw [← add_assoc,← he,mom,mom,mass]
    dsimp only [tail]
    rw [sum_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    dsimp only [r]
    split <;> simp_all only [add_mul,one_mul,add_zero]

lemma uniform_positions (hw : ∀ j ∈ s, 0 < w j) (hm : mass s w = A) (ha : 0 < A) :
    ∃ q k, Places s q (A+2) ∧ (∀ j ∈ s, 0 < q j) ∧ k ≤ A ∧
      (mom s w q = tri (A+1)+3*k ∨
       (0 < k ∧ mom s w q+2 = tri (A+1)+3*k)) := by
  have hle : s.card ≤ A := hm ▸ card_le_mass hw
  obtain ⟨p,hp⟩ := exists_places s
  obtain ⟨h1,h2⟩ := full_moment_bound hp hw hm ha
  obtain ⟨r,hr,hr',hlo,hhi⟩ := shift_to_small_surplus ha hle h1 h2
  let q (j : α) := p j+r
  have hq : Places s q (A+1) := (hp.add r).mono (Subset.refl _) hr'
  have hpos (i : α) (_ : i ∈ s) : 0 < q i := by dsimp [q]; omega
  have eq : mom s w q = mom s w p+r*A := by rw [show q=fun i => p i+r from rfl,mom_add,hm]
  let z := mom s w q - tri (A+1)
  have hz : z < A := by dsimp [z]; omega
  have ez : mom s w q = tri (A+1)+z := by dsimp [z]; omega
  have aux : ∃ f b, Places s f (A+2) ∧ (∀ j ∈ s, 0 < f j) ∧
      mom s w f = tri (A+1)+b ∧ b < 2*A ∧ b%3 ≠ 2 := by
    by_cases h : z%3=2
    · obtain ⟨f,d,hf,hfp,ef,hd,hz'⟩ := shift_suffix hq hm hpos ez h
      exact ⟨f,z+d,hf,hfp,ef,by omega,hz'⟩
    · exact ⟨q,z,hq.mono (Subset.refl _) (by omega),hpos,ez,by omega,h⟩
  obtain ⟨f,b,hf,hfp,ef,hb,hb3⟩ := aux
  exact ⟨f,(b+2)/3,hf,hfp,by omega,by omega⟩

end
end Xu
