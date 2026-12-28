import Growth.Arrange

/-! One preliminary modulus handles all templates that are sparse on one side. -/
namespace Growth
open Finset

variable {q Q D T S s B : ℕ} {ds es : List ℕ}

private theorem preliminary (hq : q.Prime) (W : ℕ) :
    ∃ S : ℕ, 0 < S ∧ q.Coprime S ∧
      (¬ q ∣ 2 → 2 ∣ S) ∧ (¬ q ∣ 7 → 7 ∣ S) ∧
      ∀ c u : ℕ, 0 < c → c < q → u ≤ W → c+u*q^2 ∣ S := by
  let F := (range (q + W*q^2 + 8)).filter fun d => ¬ q ∣ d
  let M := ∏ d ∈ F, d
  have hcop : q.Coprime M := by
    have aux (A : Finset ℕ) (hA : ∀ d ∈ A, ¬ q ∣ d) : q.Coprime (∏ d ∈ A, d) := by
      induction A using Finset.induction_on with
      | empty => simp
      | @insert a A ha ih =>
        rw [prod_insert ha]
        exact (hq.coprime_iff_not_dvd.mpr (hA _ (mem_insert_self ..))).mul_right
          (ih (fun d hd => hA _ (mem_insert_of_mem hd)))
    exact aux F (fun _ hd => (mem_filter.mp hd).2)
  have hm : 0 < M := by
    refine Nat.pos_of_ne_zero fun hz => (hq.coprime_iff_not_dvd.mp hcop) ?_
    rw [hz]; exact dvd_zero _
  have hdiv {d : ℕ} (hd : d < q + W*q^2 + 8) (hn : ¬ q ∣ d) : d ∣ M :=
    dvd_prod_of_mem (fun d => d) (show d ∈ F from mem_filter.mpr ⟨mem_range.mpr hd,hn⟩)
  refine ⟨M,hm,hcop,hdiv (by omega),hdiv (by omega),?_⟩
  intro c u hc hc' hu
  apply hdiv
  · have := Nat.mul_le_mul_right (q^2) hu
    omega
  · intro hh
    have hd : q ∣ u*q^2 := dvd_mul_of_dvd_right (dvd_pow_self q (by decide)) _
    have := Nat.le_of_dvd hc ((Nat.dvd_add_iff_left hd).mpr hh)
    omega

private theorem sum_small (hv : valid Q ds) :
    ds.sum ≤ (ds.count Q + cost Q ds) * Q := by
  induction ds with
  | nil => simp [cost]
  | cons d ds ih =>
    have hd := hv _ (List.mem_cons_self ..)
    have hs := ih (valid_tail hv)
    rw [List.sum_cons,List.count_cons,cost]
    simp only [fee,beq_iff_eq,add_mul] at *
    split_ifs <;> simp only [one_mul,zero_mul] <;> omega

private theorem dot_zero (q : ℕ) (hz : ds.sum = 0) (es : List ℕ) :
    dot q ds es = 0 := by
  induction ds generalizing es with
  | nil => simp [dot]
  | cons d ds ih =>
    rw [List.sum_cons] at hz
    cases es with
    | nil => rfl
    | cons e es => rw [dot, show d=0 by omega, zero_mul, zero_add, ih (by omega)]

private theorem sparse_end {c : ℕ} (hD : q^D ≡ 1 [MOD S]) (hm : Move D (List.replicate s 2) es)
    (hS : S ∣ row q Q es)
    (hdiv : ∀ c u : ℕ, 0 < c → c < q → u ≤ (4096+T)*Q → c+u*q^2 ∣ S)
    (hc : 0 < c) (hc' : c < q) (hl : ds.length = es.length)
    (hv : valid Q ds) (ht : cost Q ds ≤ T) (hcnt : ds.count Q < 4096)
    (hcop : (row q Q es).Coprime (c + dot q ds es)) :
    c + dot q ds es = 1 := by
  have hsum := (sum_small hv).trans (Nat.mul_le_mul_right Q (show ds.count Q + cost Q ds ≤ 4096+T by omega))
  have hd := hdiv _ _ hc hc' hsum
  have hk := (move_dot hD hm ds).add_left c
  rw [dot_replicate _ _ _ _ (hl.trans (hm.length_eq.symm.trans List.length_replicate))] at hk
  have hx := Nat.eq_one_of_dvd_coprimes hcop (dvd_trans hd hS) ((hk.dvd_iff hd).mpr (dvd_refl _))
  have hq : 0 < q := by omega
  have hh : 0 < q^2 := by positivity
  have hu := Nat.le_mul_of_pos_right ds.sum hh
  rw [dot_zero q (by omega : ds.sum = 0)]
  omega

theorem row_dvd (q : ℕ) (hT : 0 < T) (es : List ℕ) : q ∣ row q (q^T) es :=
  Nat.dvd_add (dvd_refl q) (dvd_mul_of_dvd_left (dvd_pow_self q hT.ne') _)

/-- All templates of bounded cost have been excluded apart from the endpoints. -/
def Covered (q Q T : ℕ) (es : List ℕ) : Prop :=
  ∀ c ds, 0 < c → c < q → ds.length = es.length → valid Q ds → cost Q ds ≤ T →
    (row q Q es).Coprime (c + dot q ds es) →
      c + dot q ds es = 1 ∨ c + dot q ds es + 1 = row q Q es

theorem build_row (hq : q.Prime) (hT : 0 < T) (B : ℕ) :
    ∃ es, es ≠ [] ∧ good q (q^T) es ∧ B < row q (q^T) es ∧
      2 ∣ row q (q^T) es ∧ 7 ∣ row q (q^T) es ∧ Covered q (q^T) T es := by
  obtain ⟨M,hM,hcop,h2,h7,hdiv⟩ := preliminary hq ((4096+T)*q^T)
  obtain ⟨D,hD,hper⟩ := period hM hcop
  obtain ⟨s,hs,hsize⟩ := choose_count hM ((hcop.pow_left T).mul_left (hcop.pow_left 2)) q 0
  obtain ⟨fs,hm,hg,hB,hbal⟩ := arrange hq.one_lt hD
    (by simpa using hs : 0 < (List.replicate s 2).length) T B
  have hS : M ∣ row q (q^T) fs := by
    have hh := move_row hper hm (q^T)
    rw [row_replicate] at hh
    exact (hh.dvd_iff (dvd_refl _)).mpr hsize
  have hdb (i : ℕ) (h : ¬ q ∣ i → i ∣ M) (hi : i.Prime) : i ∣ row q (q^T) fs := by
    by_cases hd : q ∣ i
    · rw [(hi.dvd_iff_eq hq.ne_one).mp hd]
      exact row_dvd q hT _
    · exact dvd_trans (h hd) hS
  have hlen := hm.length_eq
  rw [List.length_replicate] at hlen
  refine ⟨fs,List.ne_nil_of_length_pos (by omega),hg,hB,hdb _ h2 Nat.prime_two,
    hdb _ h7 Nat.prime_seven,?_⟩
  intro c ds hc hc' hl hv ht hk
  by_cases hfull : ds.count (q^T) < 4096
  · exact Or.inl (sparse_end hper hm hS hdiv hc hc' hl hv ht hfull hk)
  by_cases hzero : ds.count 0 < 4096
  · obtain ⟨hlen',hcost,hcnt⟩ := comp_info hv
    have heq := row_split hc'.le hv hl
    have hcop' : (row q (q^T) fs).Coprime (q-c+dot q (comp (q^T) ds) fs) := by
      have hh := (Nat.coprime_self_sub_right (show c+dot q ds fs ≤ row q (q^T) fs by omega)).mpr hk
      rwa [show row q (q^T) fs - (c+dot q ds fs) = q-c+dot q (comp (q^T) ds) fs by omega] at hh
    have hend := sparse_end hper hm hS hdiv (by omega : 0 < q-c) (by omega)
      (hlen'.trans hl) (valid_comp _ _) (by omega) (by omega) hcop'
    right; omega
  exact False.elim (hbal c ds hc'.le hl hv ⟨by omega,by omega⟩ hk)
end Growth
