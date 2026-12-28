import Packed

/-! Every retained bit comes from a packing. Every admissible packing is
    dominated by a retained bit of its own frontier and flag. When the
    baseline rises, the discarded lowest layer must already be covered
    by the next layer. These conditions are verified during computation. -/
namespace Strip

structure Inv (h t z : Nat) (A : Board) : Prop where
  sound : ∀ b i, A.hit b i → ∃ (P : List Tile) (q : Nat), Past h t P ∧
    b=flag h t (occ h P) ∧ i=pos h t P q ∧ z+q=P.length+2
  cover : ∀ P, Past h t P → ∃ q, A.hit (flag h t (occ h P)) (pos h t P q) ∧
    P.length+2 ≤ z+q

variable {h t z i j : Nat} {A : Board} {P : List Tile}

def start (h : Nat) : Board := ⟨1 <<< (2*3^h),0⟩

theorem inv_start (h : Nat) : Inv h 0 0 (start h) := by
  constructor
  · intro b i m
    cases b
    · refine ⟨[],2,pStart h,rfl,?_,rfl⟩
      rw [(singleton ..).mp m];simp [pos,mass,occ]
    · exact (no_zero _ m).elim
  · intro P H; rw [past_zero H]
    refine ⟨2,?_,by simp⟩
    change has (1 <<< (2*3^h)) (pos h 0 [] 2)
    rw [singleton];simp [pos,mass,occ]

theorem pos_perm {P Q : List Tile} (p : P.Perm Q) (h t q : Nat) :
    pos h t P q = pos h t Q q := by
  unfold pos occ
  rw [mass_perm (p.flatMap_right (cells h))]

theorem raw_inv (hh : 3≤h) (s : A.small h) (I : Inv h t z A) :
    Inv h (t+1) z (raw h (t%h) A) := by
  have hr := Nat.mod_lt t (show h>0 by omega)
  constructor
  · intro a j y
    obtain ⟨i,b,m,u⟩ := (raw_iff hr s).mp y
    obtain ⟨P,q,H,rfl,rfl,e⟩ := I.sound _ _ m
    rcases u with v|⟨d,v,y',a'⟩
    · obtain ⟨fa,je⟩ := (idle_iff hh H q j a).mp v
      exact ⟨P,q,later H,fa,je,e⟩
    · have C := (permit_iff hh H q d).mp v
      refine ⟨(t,d)::P,q+1,extend hh H C,a'.trans (advance_flag hh H q C).symm,
        y'.trans (advance_pos hh H q C).symm,?_⟩
      rw [List.length_cons];omega
  · intro P H
    rcases split_past H with a|⟨d,Q,b,c,p⟩
    · obtain ⟨q,m,k⟩ := I.cover _ a
      exact ⟨q,(raw_iff hr s).mpr ⟨_,_,m,.inl ((idle_iff hh a q _ _).mpr ⟨rfl,rfl⟩)⟩,k⟩
    · obtain ⟨q,m,k⟩ := I.cover _ b
      refine ⟨q+1,?_,?_⟩
      · rw [pos_perm p,flag_perm (u:=occ h P) (v:=occ h ((t,d)::Q)) (p.flatMap_right (cells h))]
        exact (raw_iff hr s).mpr ⟨_,_,m,.inr ⟨d,(permit_iff hh b q d).mpr c,
          advance_pos hh b q c,advance_flag hh b q c⟩⟩
      · rw [p.length_eq,List.length_cons];omega

def bounded (h : Nat) (A : Board) : Bool :=
  (A.main >>> cap h == 0) && (A.rare >>> cap h == 0)

theorem small_ok (e : bounded h A=true) : A.small h := by
  simp only [bounded,Bool.and_eq_true,beq_iff_eq] at e
  intro b i m
  cases b with
  | false => exact shr_small e.1 m
  | true => exact shr_small e.2 m

def dropOK (h v : Nat) : Bool :=
  let low := v &&& ones (3^h)
  (low &&& (v >>> 3^h)) == low

def safe (h : Nat) (A : Board) : Bool :=
  dropOK h A.main && dropOK h A.rare

def lower (h : Nat) (A : Board) : Board := ⟨A.main >>> 3^h, A.rare >>> 3^h⟩

theorem lowered {b : Bool} : (lower h A).hit b i ↔ A.hit b (3^h+i) := by
  cases b <;> exact hshr ..

theorem drop_help {v : Nat} (e : dropOK h v=true) (m : has v i) (hi : i<3^h) :
    has (v >>> 3^h) i := by
  simp only [dropOK,beq_iff_eq] at e
  exact cover_bit e ((hand ..).mpr ⟨m,(hones ..).mpr hi⟩)

theorem rescue {b : Bool} (e : safe h A=true) (m : A.hit b i) (hi : i<3^h) :
    (lower h A).hit b i := by
  simp only [safe,Bool.and_eq_true] at e
  cases b with
  | false => exact drop_help e.1 m hi
  | true => exact drop_help e.2 m hi

theorem pos_succ (h t : Nat) (P : List Tile) (q : Nat) :
    pos h t P (q+1) = 3^h+pos h t P q := by
  unfold pos;rw [Nat.succ_mul];omega

theorem inv_lower (hh : 3≤h) (e : safe h A=true) (I : Inv h t z A) :
    Inv h t (z+1) (lower h A) := by
  constructor
  · intro b i m
    obtain ⟨P,q,H,f,u,l⟩ := I.sound _ _ (lowered.mp m)
    cases q with
    | zero =>
      have bd := (H.digits hh).1
      simp only [pos,Nat.zero_mul,Nat.add_zero] at u
      omega
    | succ q =>
      rw [pos_succ] at u
      exact ⟨P,q,H,f,by omega,by omega⟩
  · intro P H
    obtain ⟨q,m,l⟩ := I.cover _ H
    cases q with
    | zero =>
      have bd : pos h t P 0<3^h := by simpa [pos] using (H.digits hh).1
      exact ⟨0,rescue e m bd,by omega⟩
    | succ q =>
      rw [pos_succ] at m
      exact ⟨q,lowered.mpr m,by omega⟩

/-- Read the largest score at an empty frontier. Nine layers suffice if
    the separately tested size bound holds. -/
def reads (h : Nat) (A : Board) (q : Nat) : Bool :=
  (A.main >>> cap h == 0) && A.main.testBit (q*3^h) &&
  (List.range 9).all (fun i => decide (i≤q) || !(A.main.testBit (i*3^h)))

theorem read_ok {q : Nat} (e : reads h A q=true) :
    A.hit false (q*3^h) ∧ ∀ i, A.hit false (i*3^h) → i ≤ q := by
  simp only [reads,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.mem_range,
    Bool.or_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at e
  refine ⟨e.1.2,?_⟩
  intro i m
  have b := shr_small e.1.1 m
  have bl : i < 9 := by
    unfold cap at b
    rw [Nat.pow_add,Nat.mul_comm] at b
    exact Nat.lt_of_mul_lt_mul_left b
  rcases e.2 i bl with v|v
  · exact v
  · change A.main.testBit (i*3^h)=true at m
    rw [v] at m;contradiction

theorem inv_exact {n g q : Nat} (hh : 3≤h) (I : Inv h (h*n) z A)
    (e : reads h A q=true) (l : 4*(z+q)+g=h*n+8) : Exact h n g := by
  obtain ⟨m,x⟩ := read_ok e
  obtain ⟨P,j,H,_,eq,me⟩ := I.sound _ _ m
  have hm := (H.digits hh).1
  unfold pos at eq
  have eqj := congrArg (fun u => u/3^h) eq
  simp only [Nat.add_mul_div_right _ _ (ppos h),Nat.div_eq_of_lt hm,
    Nat.zero_add,Nat.mul_div_cancel _ (ppos h)] at eqj
  change q=j at eqj
  have zero : mass h (h*n) (occ h P)=0 := by rw [eqj] at eq;omega
  refine ⟨⟨P,(past_pack H).mpr zero,by omega⟩,?_⟩
  intro Q hQ
  have HQ := packing_past hQ
  obtain ⟨r,mr,cr⟩ := I.cover Q HQ
  have u := (past_pack HQ).mp hQ
  rw [flag_empty u,pos,u,Nat.zero_add] at mr
  have := x r mr
  omega
end Strip
