import Chung.Base

/-! Positional templates for the upper and lower indices. -/
namespace Growth

def total (q : ℕ) : List ℕ → ℕ
  | [] => 0
  | e::es => q^e + total q es

def row (q Q : ℕ) (es : List ℕ) : ℕ := q + Q * total q es

def dot (q : ℕ) : List ℕ → List ℕ → ℕ
  | d::ds, e::es => d*q^e + dot q ds es
  | _, _ => 0

def comp (Q : ℕ) (ds : List ℕ) : List ℕ := ds.map (fun d => Q-d)

def valid (Q : ℕ) (ds : List ℕ) : Prop := ∀ d ∈ ds, d ≤ Q

def fee (Q d : ℕ) := if d = 0 ∨ d = Q then 0 else 1

def cost (Q : ℕ) : List ℕ → ℕ
  | [] => 0
  | d::ds => fee Q d + cost Q ds

def balanced (Q : ℕ) (ds : List ℕ) : Prop := 4096 ≤ ds.count Q ∧ 4096 ≤ ds.count 0

def good (q Q : ℕ) : List ℕ → Prop
  | [] => True
  | e::es => 2 ≤ e ∧ row q Q es + 4 < q^e ∧ good q Q es

/-- Each exponent can move independently by a nonnegative multiple of D. -/
abbrev Move (D : ℕ) : List ℕ → List ℕ → Prop :=
  List.Forall₂ (fun x y => ∃ i : ℕ, y = x+D*i)

variable {q Q D D' m c : ℕ} {ds es fs gs : List ℕ}

theorem good_cons (q Q e : ℕ) (es : List ℕ) :
    good q Q (e::es) ↔ 2 ≤ e ∧ row q Q es + 4 < q^e ∧ good q Q es := Iff.rfl

theorem row_nil (q Q : ℕ) : row q Q [] = q := by
  simp [row,total]

theorem row_cons (q Q e : ℕ) (es : List ℕ) :
    row q Q (e::es) = row q Q es + Q*q^e := by
  simp only [row,total]
  ring

theorem dot_replicate (q i : ℕ) (ds : List ℕ) (s : ℕ) (h : ds.length = s) :
    dot q ds (List.replicate s i) = ds.sum * q^i := by
  subst s
  induction ds with
  | nil => simp [dot]
  | cons d ds ih => simp [dot,List.replicate_succ,ih,add_mul]

theorem row_replicate (q Q i s : ℕ) :
    row q Q (List.replicate s i) = q+s*(Q*q^i) := by
  induction s with
  | zero => simp [row,total]
  | succ s ih => rw [List.replicate_succ,row_cons,ih]; ring

theorem comp_cons (Q d : ℕ) (ds : List ℕ) :
    comp Q (d::ds) = (Q-d) :: comp Q ds := rfl

theorem valid_tail {d : ℕ} (h : valid Q (d::ds)) : valid Q ds :=
  fun _ hh => h _ (List.mem_cons_of_mem _ hh)

theorem valid_comp (Q : ℕ) (ds : List ℕ) : valid Q (comp Q ds) := by
  intro d hd
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hd
  omega

theorem comp_info (h : valid Q ds) :
    (comp Q ds).length = ds.length ∧ cost Q (comp Q ds) = cost Q ds ∧
    (comp Q ds).count Q = ds.count 0 := by
  induction ds with
  | nil => simp [comp,cost]
  | cons d ds ih =>
    have hd := h d (List.mem_cons_self ..)
    obtain ⟨hl,hc,ht⟩ := ih (valid_tail h)
    have hf : fee Q (Q-d) = fee Q d := by
      unfold fee
      split_ifs <;> omega
    simp only [comp_cons,List.length_cons,hl,cost,hf,hc,List.count_cons,ht,beq_iff_eq]
    simp [show (Q-d=Q) = (d=0) by apply propext; omega]

theorem row_split (hc : c ≤ q) (hv : valid Q ds) (hl : ds.length = es.length) :
    row q Q es = (c + dot q ds es) + (q-c + dot q (comp Q ds) es) := by
  have hx : Q * total q es = dot q ds es + dot q (comp Q ds) es := by
    induction ds generalizing es with
    | nil =>
      cases es with
      | nil => simp [total,dot]
      | cons => simp at hl
    | cons d ds ih =>
      cases es with
      | nil => simp at hl
      | cons e es =>
        have hd := hv d (List.mem_cons_self ..)
        have hh := ih (valid_tail hv) (Nat.succ.inj hl)
        rw [comp_cons,total,mul_add,hh,dot,dot,Nat.sub_mul]
        have hh' := Nat.mul_le_mul_right (q^e) hd
        omega
  unfold row
  omega

theorem stay (D : ℕ) (es : List ℕ) : Move D es es := by
  induction es with
  | nil => exact .nil
  | cons e es ih => exact .cons ⟨0,by simp⟩ ih

theorem move_trans (h : Move D es fs) (hd : D ∣ D') (h' : Move D' fs gs) :
    Move D es gs := by
  obtain ⟨j,rfl⟩ := hd
  induction h generalizing gs with
  | nil => cases h'; exact .nil
  | cons he _ ih =>
    cases h' with
    | cons hf hfs =>
      obtain ⟨a,rfl⟩ := he
      obtain ⟨b,rfl⟩ := hf
      exact .cons ⟨a+j*b,by ring⟩ (ih hfs)

theorem move_pow {e f : ℕ} (hD : q^D ≡ 1 [MOD m]) (h : ∃ a, f = e + D*a) :
    q^f ≡ q^e [MOD m] := by
  obtain ⟨a,rfl⟩ := h
  rw [pow_add,pow_mul]
  simpa only [one_pow, mul_one] using (hD.pow a).mul_left (q^e)

theorem move_dot (hD : q^D ≡ 1 [MOD m]) (h : Move D es fs) (ds : List ℕ) :
    dot q ds fs ≡ dot q ds es [MOD m] := by
  induction h generalizing ds with
  | nil => exact .refl _
  | cons he _ ih =>
    cases ds with
    | nil => exact .refl _
    | cons d ds => exact ((move_pow hD he).mul_left d).add (ih ds)

theorem move_row (hD : q^D ≡ 1 [MOD m]) (h : Move D es fs) (Q : ℕ) :
    row q Q fs ≡ row q Q es [MOD m] := by
  induction h with
  | nil => exact .refl _
  | cons he _ ih => rw [row_cons,row_cons]; exact ih.add ((move_pow hD he).mul_left Q)

end Growth
