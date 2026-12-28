import Series

/-! Boolean checker for the rational function identities. The historical
tables are shared by all checks in one width. Only the final three closed
Boolean expressions in Functions.lean use native_decide. -/
namespace Grid.Exact
variable {m p q b n k : Nat}

def history (A : Square m (List (State m))) : Nat → List (Table m)
  | 0 => [seed m]
  | n+1 =>
    let h := history A n
    advance A (h.headD (seed m)) :: h

theorem head_history (A : Square m (List (State m))) (n : Nat) :
    (history A n).headD (seed m) = iterate A n := by
  induction n with
  | zero => rfl
  | succ i ih =>
    rw [history,List.headD_cons,ih,iterate]

theorem get_history (A : Square m (List (State m))) (hk : k ≤ n) :
    (history A n)[k]? = some (iterate A (n-k)) := by
  induction n generalizing k with
  | zero => have : k = 0 := by omega
            subst k
            rfl
  | succ j ih =>
    cases k with
    | zero =>
      rw [history,List.getElem?_cons_zero,head_history,Nat.sub_zero,iterate]
    | succ i =>
      rw [history,List.getElem?_cons_succ,Nat.succ_sub_succ,ih (by omega)]

/- Keep the list and fallback as data, so a partial application cannot
re-evaluate the whole history on every lookup. -/
structure Cache (m : Nat) where
  tables : List (Table m)
  fallback : Table m

def cache (m n : Nat) : Cache m := ⟨history (arcs m) n, seed m⟩

def lookup (n : Nat) (c : Cache m) (i : Nat) : Table m :=
  c.tables[n-i]?.getD c.fallback

def saved (m n : Nat) : Nat → Table m := lookup n (cache m n)

theorem saved_eq (m : Nat) (h : k ≤ n) : saved m n k = T m k := by
  simp only [saved,lookup,cache]
  rw [get_history _ (Nat.sub_le n k),Nat.sub_sub_self h]
  rfl

def checkRelation (l : List Int) (q : Nat) (f : Nat → Score) : Bool :=
  (List.range l.length).all (fun i => price (f i) == price (pay (q*i) (f 0))) &&
  decide (linear l (fun i => (ways (f i) : Int)) = 0)

theorem checked_relation {l : List Int} {f g : Nat → Score}
    (ok : checkRelation l q f) (eq : ∀ i, i < l.length → f i = g i) : Relation l q g := by
  simp only [checkRelation,Bool.and_eq_true,List.all_eq_true,List.mem_range,beq_iff_eq,
    decide_eq_true_eq] at ok
  constructor
  · intro i hi
    rw [← eq i hi,← eq 0 (by omega)]
    exact ok.1 i hi
  · refine Eq.trans (linear_congr (g := fun i => (ways (f i) : Int)) _ ?_) ok.2
    intro i hi
    rw [← eq i hi]

def checkVector (m p q b n : Nat) (l : List Int) (H : Nat → Table m) : Bool :=
  decide (b + p*l.length ≤ n) &&
    (cols m).all (fun x => (cols m).all (fun y =>
      checkRelation (1::l) q (fun i => entry (H (b+p*i)) (x,y))))

theorem checked_vector {l : List Int}
    (ok : checkVector m p q b n l (saved m n)) : VectorLaw m p q b (1::l) := by
  simp only [checkVector,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  intro s
  apply checked_relation (ok.2 s.1 (mem_cols _) s.2 (mem_cols _))
  intro i hi
  have hh : i ≤ l.length := Nat.le_of_lt_succ hi
  have he := Nat.mul_le_mul_left p hh
  rw [saved_eq m (n:=n) (k:=b+p*i) (by omega)]

theorem coefficient_congr (d : List Int) {f g : Nat → Int}
    (e : ∀ i, i ≤ k → f i = g i) : coefficient d f k = coefficient d g k := by
  induction d generalizing k with
  | nil => rfl
  | cons a d ih =>
    cases k with
    | zero => rw [coefficient,coefficient,e _ (Nat.le_refl _)]
    | succ j =>
      rw [coefficient,coefficient,e _ (Nat.le_refl _),ih (fun i hi => e _ (by omega))]

def checkRow (m p b n u d : Nat) (H : Nat → Table m) (row : Formula) : Bool :=
  let stop := u + row.den.length + d
  decide (b ≤ row.r+p*u) && decide (row.den.head? = some 1) &&
    decide (row.num.length ≤ u+row.den.length) && decide (row.r+p*stop ≤ n) &&
    (List.range stop).all (fun j =>
      decide (coefficient row.den (fun i => (ways (finish (H (row.r+p*i))) : Int)) j =
              nth row.num j))

theorem checked_row {u : Nat} {l : List Int} (h : VectorLaw m p q b (1::l))
    {row : Formula} (ok : checkRow m p b n u l.length (saved m n) row) :
    Valid m p row := by
  simp only [checkRow,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨hu,head⟩,len⟩,bound⟩,init⟩ := ok
  apply formula h row hu head len
  intro j hj
  refine Eq.trans (coefficient_congr _ ?_) (init j hj)
  intro i hi
  have he := Nat.mul_le_mul_left p (show i ≤ u+row.den.length+l.length by omega)
  rw [saved_eq _ (n:=n) (k:=row.r+p*i) (by omega)]
  rfl

@[noinline] def auditCache (m p q b n u : Nat) (l : List Int) (rows : List Formula)
    (c : Cache m) : Bool :=
  let H := lookup n c
  checkVector m p q b n l H &&
    decide (rows.map Formula.r = (List.range p).map Nat.succ) &&
    rows.all (checkRow m p b n u l.length H)

def certificate (m p q b n u : Nat) (l : List Int) (rows : List Formula) : Bool :=
  auditCache m p q b n u l rows (cache m n)

def AllSeries (m p : Nat) (rows : List Formula) : Prop :=
  (∀ k, ∃ g, Coordinates.Result m k g (zeta m k)) ∧
  rows.map Formula.r = (List.range p).map Nat.succ ∧
  ∀ row ∈ rows, Valid m p row

theorem checked {l : List Int} {rows : List Formula} {u : Nat}
    (ok : certificate m p q b n u l rows) : AllSeries m p rows := by
  simp only [certificate,auditCache,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  exact ⟨zeta_spec m,ok.1.2, fun row hr => checked_row (checked_vector ok.1.1) (ok.2 row hr)⟩

#print axioms checked

end Grid.Exact
