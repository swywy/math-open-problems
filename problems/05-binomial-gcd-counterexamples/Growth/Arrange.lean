import Growth.Assign

/-! Finitely many templates, with a common step refined after each one. -/
namespace Growth

private def lists (Q : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | n+1 => (List.range (Q+1)).flatMap (fun d => (lists Q n).map (d :: ·))

private theorem in_lists {Q s : ℕ} {ds : List ℕ} (hl : ds.length = s) (hv : valid Q ds) :
    ds ∈ lists Q s := by
  subst s
  induction ds with
  | nil => simp [lists]
  | cons d ds ih =>
    have hd := hv _ (List.mem_cons_self ..)
    rw [List.length_cons,lists]
    exact List.mem_flatMap.mpr ⟨d,List.mem_range.mpr (by omega),
      List.mem_map.mpr ⟨ds,ih (valid_tail hv),rfl⟩⟩

variable {q Q T D B : ℕ} {es : List ℕ}

private theorem space_out (hq : 1 < q) (hQ : 0 < Q) (hD : 0 < D)
    (B : ℕ) (es : List ℕ) :
    ∃ fs, Move D es fs ∧ good q Q fs ∧ (0 < es.length → B < row q Q fs) := by
  induction es with
  | nil => exact ⟨[],.nil,trivial,by simp⟩
  | cons e es ih =>
    obtain ⟨fs,hfs,hg,_⟩ := ih
    let t := row q Q fs + B + 5
    let f := e+D*t
    have ht : t ≤ f := by
      unfold f
      have := Nat.le_mul_of_pos_left t hD
      omega
    have hf := Nat.lt_pow_self (n:=f) hq
    have hx := Nat.le_mul_of_pos_left (q^f) hQ
    unfold t at ht
    refine ⟨f::fs,.cons ⟨t,rfl⟩ hfs,?_,?_⟩
    · rw [good_cons]; exact ⟨by omega,by omega,hg⟩
    · rw [row_cons]; omega

private def relevant (q Q s : ℕ) (z : ℕ × List ℕ) :=
  z.1 ≤ q ∧ z.2.length = s ∧ valid Q z.2 ∧ balanced Q z.2

private def excluded (q Q : ℕ) (es : List ℕ) (z : ℕ × List ℕ) :=
  ¬ (row q Q es).Coprime (z.1 + dot q z.2 es)

private theorem arrange_list (hq : 1 < q) (hD : 0 < D)
    (he : 0 < es.length) (T B : ℕ) (zs : List (ℕ × List ℕ)) :
    ∃ gs, Move D es gs ∧ good q (q^T) gs ∧ B < row q (q^T) gs ∧
      ∀ z ∈ zs, relevant q (q^T) es.length z → excluded q (q^T) gs z := by
  induction zs generalizing es D with
  | nil =>
    obtain ⟨fs,hfs,hg,hh⟩ := space_out hq (show 0 < q^T by positivity) hD B es
    exact ⟨fs,hfs,hg,hh he,by simp⟩
  | cons z zs ih =>
    obtain ⟨fs,D',hm,hd,hD',hnew⟩ :
        ∃ fs D', Move D es fs ∧ D ∣ D' ∧ 0 < D' ∧
          ∀ gs, Move D' fs gs → relevant q (q^T) es.length z → excluded q (q^T) gs z := by
      by_cases hz : relevant q (q^T) es.length z
      · obtain ⟨hc,hl,hv,hb⟩ := hz
        obtain ⟨fs,p,hm,hp,hpq,h1,h2⟩ := fix_balanced hq hD hc hl hv hb
        obtain ⟨F,hF,hper⟩ := period hp.pos (hp.coprime_iff_not_dvd.mpr hpq).symm
        refine ⟨fs,D*F,hm,Nat.dvd_mul_right _ _,Nat.mul_pos hD hF,?_⟩
        intro gs hg _ hcop
        have hg' := move_trans (stay F fs) (Nat.dvd_mul_left F D) hg
        have hr := ((move_row hper hg' (q^T)).dvd_iff (dvd_refl p)).mpr h1
        have hk := (((move_dot hper hg' z.2).add_left z.1).dvd_iff (dvd_refl p)).mpr h2
        exact hp.ne_one (Nat.eq_one_of_dvd_coprimes hcop hr hk)
      · exact ⟨es,D,stay D es,dvd_refl _,hD,fun _ _ hz' => False.elim (hz hz')⟩
    obtain ⟨gs,hg,hgood,hlg,hold⟩ := ih hD' (hm.length_eq ▸ he : 0 < fs.length)
    refine ⟨gs,move_trans hm hd hg,hgood,hlg,?_⟩
    intro y hy hy'
    rcases List.mem_cons.mp hy with rfl|hy
    · exact hnew gs hg hy'
    · exact hold y hy (by rw [←hm.length_eq]; exact hy')

theorem arrange (hq : 1 < q) (hD : 0 < D)
    (he : 0 < es.length) (T B : ℕ) :
    ∃ gs, Move D es gs ∧ good q (q^T) gs ∧ B < row q (q^T) gs ∧
      ∀ c ds, c ≤ q → ds.length = gs.length → valid (q^T) ds → balanced (q^T) ds →
        ¬ (row q (q^T) gs).Coprime (c + dot q ds gs) := by
  obtain ⟨gs,hm,hg,hl,hr⟩ := arrange_list hq hD he T B
    ((List.range (q+1)).product (lists (q^T) es.length))
  refine ⟨gs,hm,hg,hl,?_⟩
  intro c ds hc hlen hv hb
  have hlen' := hlen.trans hm.length_eq.symm
  exact hr (c,ds) (List.mem_product.mpr ⟨List.mem_range.mpr (by omega),in_lists hlen' hv⟩)
    ⟨hc,hlen',hv,hb⟩

end Growth
