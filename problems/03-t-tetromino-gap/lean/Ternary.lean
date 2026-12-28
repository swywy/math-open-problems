import Std

/-! Frontier digits. The arithmetic statements in this file do not use the tile rules. -/
namespace Strip

def digit (x i : Nat) : Nat := x / 3^i % 3

theorem ppos (i : Nat) : 0 < 3^i := Nat.pow_pos (by decide)

theorem digit_mod (x i : Nat) : digit x i = x % 3^(i+1) / 3^i := by
  unfold digit
  rw [Nat.pow_succ]
  have e := Nat.mod_add_div x (3^i*3)
  have e' := congrArg (fun z => z / 3^i) e
  dsimp at e'
  rw [Nat.mul_assoc, Nat.add_mul_div_left _ _ (ppos i)] at e'
  rw [← e', Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by
    exact Nat.mod_lt _ (Nat.mul_pos (ppos i) (by decide))))

theorem digit_add_hi {i k : Nat} (h : i < k) (x c : Nat) :
    digit (x + c * 3^k) i = digit x i := by
  obtain ⟨m,hm⟩ := Nat.pow_dvd_pow 3 (show i+1 ≤ k from h)
  rw [digit_mod, digit_mod x, hm, Nat.mul_comm c, Nat.mul_assoc, Nat.add_mul_mod_self_left]

theorem add_digit_same {i x : Nat} (h : digit x i < 2) :
    digit (x + 3^i) i = digit x i + 1 := by
  unfold digit at *
  have e := Nat.add_mul_div_left x 1 (ppos i)
  rw [Nat.mul_one] at e
  rw [e]
  omega

theorem div_add_digit {i k x : Nat} (hi : i < k) (h : digit x i < 2) :
    (x + 3^i) / 3^k = x / 3^k := by
  obtain ⟨m,hm⟩ := Nat.pow_dvd_pow 3 (show i+1 ≤ k from hi)
  have e := Nat.add_mul_div_left x 1 (ppos i)
  rw [Nat.mul_one] at e
  rw [hm, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul x, Nat.pow_succ,
      ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul x, e]
  unfold digit at h
  have z : (x / 3^i + 1) / 3 = x / 3^i / 3 := by omega
  rw [z]

theorem add_digit_other {i k x : Nat} (hi : i ≠ k) (h : digit x i < 2) :
    digit (x + 3^i) k = digit x k := by
  rcases Nat.lt_or_gt_of_ne hi with hl|hl
  · unfold digit
    rw [div_add_digit hl h]
  · simpa using digit_add_hi hl x 1

theorem add_digit_lt {i w x : Nat} (hi : i < w) (h : digit x i < 2) (hw : x < 3^w) :
    x + 3^i < 3^w := by
  have e := div_add_digit hi h
  rw [Nat.div_eq_of_lt hw] at e
  exact Nat.lt_of_div_eq_zero (ppos w) e

def mass (w t : Nat) (u : List Nat) : Nat :=
  (u.map (fun j => if t ≤ j then 3^(j%w) else 0)).sum

def bit (u : List Nat) (x : Nat) : Nat := if x ∈ u then 1 else 0

theorem mass_cons (w t j : Nat) (u : List Nat) :
    mass w t (j::u) = mass w t u + (if t ≤ j then 3^(j%w) else 0) := by
  simp [mass,Nat.add_comm]

theorem mass_append (w t : Nat) (u v : List Nat) :
    mass w t (u++v) = mass w t u + mass w t v := by
  simp [mass]

theorem mass_perm {u v : List Nat} (p : u.Perm v) (w t : Nat) :
    mass w t u = mass w t v := by
  induction p with
  | nil => rfl
  | cons _ _ ih => rw [mass_cons, mass_cons, ih]
  | swap => rw [mass_cons, mass_cons, mass_cons, mass_cons]; omega
  | trans _ _ ih jh => exact ih.trans jh

theorem mass_step {u : List Nat} (hn : u.Nodup) (w t : Nat) :
    mass w t u = mass w (t+1) u + (if t ∈ u then 3^(t%w) else 0) := by
  induction u with
  | nil => simp [mass]
  | cons j u ih =>
    obtain ⟨hj,hu⟩ := List.nodup_cons.mp hn
    rw [mass_cons, mass_cons, ih hu]
    simp only [List.mem_cons]
    by_cases h : t=j
    · subst j; simp [hj]
    · have eq : t ≤ j ↔ t+1 ≤ j := by omega
      simp only [eq,h,false_or]; omega

theorem mass_zero {u : List Nat} {w t : Nat} :
    mass w t u = 0 ↔ ∀ j ∈ u, j < t := by
  induction u with
  | nil => simp [mass]
  | cons j u ih =>
    rw [mass_cons, Nat.add_eq_zero_iff, ih,List.forall_mem_cons]
    by_cases hj : t ≤ j
    · simp [hj, Nat.not_lt.mpr hj]
    · simp [hj,Nat.lt_of_not_ge hj]

theorem mod_unique {w t i k : Nat} (hi : t ≤ i) (hi' : i < t+w)
    (hk : t ≤ k) (hk' : k < t+w) (he : i%w = k%w) : i=k := by
  have ei := Nat.div_add_mod i w
  have ek := Nat.div_add_mod k w
  have m₁ : i/w ≤ k/w := by
    apply Nat.le_of_not_gt; intro hh
    have := Nat.mul_le_mul_left w (show k/w+1 ≤ i/w by omega)
    rw [Nat.mul_succ] at this
    omega
  have m₂ : k/w ≤ i/w := by
    apply Nat.le_of_not_gt; intro hh
    have := Nat.mul_le_mul_left w (show i/w+1 ≤ k/w by omega)
    rw [Nat.mul_succ] at this
    omega
  rw [show i/w=k/w by omega] at ei; omega

theorem frontier_digits {w t : Nat} (hw : 0 < w) {u : List Nat} (hn : u.Nodup)
    (hb : ∀ j ∈ u, j < t + 2*w) :
    mass w t u < 3^w ∧
    ∀ i, t ≤ i → i < t+w → digit (mass w t u) (i%w) = bit u i + bit u (i+w) := by
  induction u with
  | nil =>
    simp [mass, bit, digit, ppos]
  | cons j u ih =>
    obtain ⟨hj,hu⟩ := List.nodup_cons.mp hn
    obtain ⟨bj,bu⟩ := List.forall_mem_cons.mp hb
    obtain ⟨bd,hD⟩ := ih hu bu
    rw [mass_cons]
    by_cases hjt : t ≤ j
    · rw [if_pos hjt]
      obtain ⟨k,kt,kw,hjk⟩ : ∃ k, t ≤ k ∧ k < t+w ∧ (j=k ∨ j=k+w) := by
        by_cases z : j < t+w
        · exact ⟨j,hjt,z,.inl rfl⟩
        · exact ⟨j-w,by omega,by omega,.inr (by omega)⟩
      have hmod : j%w=k%w := by rcases hjk with h|h <;> simp [h,Nat.add_mod_right]
      have hlo : digit (mass w t u) (j%w) < 2 := by
        rw [hmod,hD k kt kw]
        unfold bit; rcases hjk with h|h <;> subst j <;> simp [hj] <;> split <;> omega
      refine ⟨add_digit_lt (Nat.mod_lt j hw) hlo bd, ?_⟩
      intro i h₁ h₂
      by_cases h : j%w=i%w
      · have ki := mod_unique kt kw h₁ h₂ (hmod.symm.trans h)
        subst k
        rw [h, add_digit_same (i:=i%w) (by rwa [← h]), hD i h₁ h₂]
        rcases hjk with hjk|hjk <;> subst j <;> simp [bit,hj,Nat.ne_of_gt hw] <;> omega
      · rw [add_digit_other h hlo,hD i h₁ h₂]
        have a : i ≠ j := fun e => h (by rw [e])
        have b : i+w ≠ j := fun e => h (by rw [← e,Nat.add_mod_right])
        simp [bit,a,b]
    · simp only [if_neg hjt,Nat.add_zero]
      refine ⟨bd,fun i hi hi' => ?_⟩
      rw [hD i hi hi']
      simp [bit,show i≠j by omega,show i+w≠j by omega]
end Strip
