import Ternary

/-! Ordinary geometric packing. Cell (x,y) has number x*w+y.
    No order is imposed on a packing. Every tetromino is specified by its
    first cell in this numbering and one of the four possible orientations. -/
namespace Strip

inductive Dir where
  | v     -- three cells in the left column
  | u     -- three in a row, fourth cell above the middle one
  | dn    -- three in a row, fourth cell below the middle one
  | w     -- three cells in the right column
  deriving DecidableEq, Repr

abbrev Tile := Nat × Dir

def fits (h r : Nat) : Dir → Prop
  | .v => r+2 < h
  | .u => 0 < r
  | .dn => r+1 < h
  | .w => 0 < r ∧ r+1 < h

def cells (h : Nat) (z : Tile) : List Nat :=
  let t := z.1
  match z.2 with
  | .v => [t,t+1,t+2,t+h+1]
  | .u => [t,t+h,t+2*h,t+h-1]
  | .dn => [t,t+h,t+2*h,t+h+1]
  | .w => [t,t+h-1,t+h,t+h+1]

def occ (h : Nat) (P : List Tile) : List Nat := P.flatMap (cells h)

def Packing (h n : Nat) (P : List Tile) : Prop :=
  (∀ z ∈ P, fits h (z.1 % h) z.2) ∧ (occ h P).Nodup ∧
  ∀ j ∈ occ h P, j < h*n

/-- The deficit g is attained, and no packing covers more cells. -/
def Exact (h n g : Nat) : Prop :=
  (∃ P, Packing h n P ∧ 4*P.length + g = h*n) ∧
  (∀ P, Packing h n P → 4*P.length + g ≤ h*n)

theorem occ_length (h : Nat) (P : List Tile) : (occ h P).length = 4 * P.length := by
  induction P with
  | nil => rfl
  | cons z P ih =>
    change (cells h z ++ occ h P).length = _
    rw [List.length_append, ih, List.length_cons, Nat.mul_succ]
    have : (cells h z).length = 4 := by rcases z with ⟨a,dir⟩; cases dir <;> rfl
    omega

structure Past (h t : Nat) (P : List Tile) : Prop where
  good : ∀ z ∈ P, fits h (z.1 % h) z.2
  nd : (occ h P).Nodup
  earlier : ∀ z ∈ P, z.1 < t

variable {h t n : Nat} {P : List Tile}

theorem pStart (h : Nat) : Past h 0 [] :=
  ⟨by simp, by simp [occ], by simp⟩

theorem past_zero (H : Past h 0 P) : P = [] := by
  cases P with
  | nil => rfl
  | cons z L => have := H.earlier z (by simp); omega

theorem first_mem (z : Tile) : z.1 ∈ cells h z := by
  rcases z with ⟨a,d⟩; cases d <;> simp [cells]

theorem packing_past (H : Packing h n P) : Past h (h*n) P := by
  refine ⟨H.1,H.2.1,fun z hz => H.2.2 _ ?_⟩
  exact List.mem_flatMap.mpr ⟨z,hz,first_mem z⟩

theorem Past.bound (hh : 3 ≤ h) (H : Past h t P) : ∀ j ∈ occ h P, j < t+2*h := by
  intro j hj
  obtain ⟨⟨s,d⟩,hz,hc⟩ := List.mem_flatMap.mp hj
  have he := H.earlier (s,d) hz
  change s < t at he
  cases d <;> simp only [cells,List.mem_cons,List.not_mem_nil,or_false] at hc <;> omega

/-- Beyond the current row, an occupied second slot forces the first to be occupied. -/
theorem Past.nogap (hh : 3 ≤ h) (H : Past h t P) {j : Nat}
    (hj : t < j) (hv : j+h ∈ occ h P) : j ∈ occ h P := by
  obtain ⟨⟨s,d⟩,hz,hc⟩ := List.mem_flatMap.mp hv
  have he := H.earlier (s,d) hz
  change s < t at he
  refine List.mem_flatMap.mpr ⟨(s,d),hz,?_⟩
  cases d <;> simp only [cells,List.mem_cons,List.not_mem_nil,or_false] at hc ⊢ <;> omega

theorem past_pack (H : Past h (h*n) P) :
    Packing h n P ↔ mass h (h*n) (occ h P)=0 := by
  rw [mass_zero]
  exact ⟨fun a => a.2.2,fun a => ⟨H.good,H.nd,a⟩⟩

theorem Past.digits (hh : 3 ≤ h) (H : Past h t P) :
    mass h t (occ h P) < 3^h ∧
    ∀ i, t ≤ i → i < t+h → digit (mass h t (occ h P)) (i%h) =
      bit (occ h P) i + bit (occ h P) (i+h) :=
  frontier_digits (by omega) H.nd (H.bound hh)

def Can (h t : Nat) (u : List Nat) (d : Dir) : Prop :=
  fits h (t%h) d ∧ ∀ j ∈ cells h (t,d), j ∉ u

theorem later (H : Past h t P) : Past h (t+1) P :=
  ⟨H.good,H.nd,fun z hz => Nat.lt_succ_of_lt (H.earlier z hz)⟩

theorem extend (hh : 3 ≤ h) (H : Past h t P) {d : Dir} (c : Can h t (occ h P) d) :
    Past h (t+1) ((t,d)::P) := by
  constructor
  · rw [List.forall_mem_cons]
    exact ⟨c.1,H.good⟩
  · change (cells h (t,d) ++ occ h P).Nodup
    rw [List.nodup_append]
    refine ⟨?_,H.nd,fun j hj k hk e => c.2 j hj (e.symm ▸ hk)⟩
    cases d <;> simp [cells] <;> omega
  · rw [List.forall_mem_cons]
    exact ⟨Nat.lt_succ_self t, (later H).earlier⟩

theorem split_past (H : Past h (t+1) P) :
    Past h t P ∨ ∃ (d : Dir) (Q : List Tile), Past h t Q ∧ Can h t (occ h Q) d ∧
       P.Perm ((t,d)::Q) := by
  by_cases A : ∃ d, (t,d) ∈ P
  · right
    obtain ⟨d,hd⟩ := A
    obtain ⟨u,v,hp⟩ := List.mem_iff_append.mp hd
    let Q := u++v
    have e : P.Perm ((t,d)::Q) := by rw [hp]; exact List.perm_middle
    have sub : ∀ z ∈ Q, z ∈ P :=
      fun z hz => e.mem_iff.mpr (List.mem_cons_of_mem _ hz)
    have nd : (cells h (t,d) ++ occ h Q).Nodup :=
      (List.Perm.flatMap_right (cells h) e).nodup_iff.mp H.nd
    obtain ⟨_,nq,sep⟩ := List.nodup_append.mp nd
    have free : ∀ j ∈ cells h (t,d), j ∉ occ h Q :=
      fun j hj hk => sep j hj j hk rfl
    refine ⟨d,Q,⟨fun z hz => H.good z (sub z hz),nq,?_⟩,⟨H.good _ hd,free⟩,e⟩
    intro z hz
    have lt := H.earlier z (sub z hz)
    have ne : z.1 ≠ t := by
      intro ez
      apply free t (first_mem (t,d))
      exact List.mem_flatMap.mpr ⟨z,hz,ez ▸ first_mem z⟩
    omega
  · left; refine ⟨H.good,H.nd,?_⟩
    rintro ⟨s,d⟩ hz
    have lt := H.earlier (s,d) hz
    change s < t+1 at lt
    have ne : s ≠ t := fun e => A ⟨d,e ▸ hz⟩
    change s<t;omega

def flag (h t : Nat) (u : List Nat) : Bool := decide (t ∉ u ∧ t+h ∈ u)

theorem flag_perm {u v : List Nat} (p : u.Perm v) (h t : Nat) :
    flag h t u = flag h t v := by
  unfold flag; simp only [p.mem_iff]

theorem flag_empty {u : List Nat} (h₀ : mass h t u = 0) : flag h t u = false := by
  have hz : t+h ∉ u := fun e => by have := mass_zero.mp h₀ _ e; omega
  simp [flag,hz]

end Strip
