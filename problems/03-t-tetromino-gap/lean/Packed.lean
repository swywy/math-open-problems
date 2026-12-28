import Moves
import Stripes

/-! One step on two parallel sets. A set bit has index m+q·3^h where m is
    the ternary geometry and q the relative number of T tiles. -/
namespace Strip

structure Board where
  main : Nat
  rare : Nat
  deriving DecidableEq, Repr

def Board.hit (A : Board) (b : Bool) (i : Nat) : Prop :=
  has (if b then A.rare else A.main) i

def Board.small (A : Board) (h : Nat) : Prop :=
  ∀ b i, A.hit b i → i<cap h

def select (h r : Nat) (A : Board) := A.main &&& mask h r 0
def opened (h r : Nat) (A : Board) := A.rare ||| select h r A

def idleSet (h r : Nat) (A : Board) : Nat :=
  opened h r A ||| ((A.main &&& (mask h r 1 ||| mask h r 2)) >>> 3^r)

def nextMask (h r : Nat) (a : Bool) : Nat := mask h (r+1) (if a then 0 else 1)

def source (h r : Nat) (A : Board) (a : Bool) : Dir → Nat
  | .v => if r+2<h ∧ a=false then
      opened h r A &&& mask h (r+1) 0 &&& mask h (r+2) 0 else 0
  | .u => if 0<r ∧ a=false then select h r A &&& mask h (r-1) 0 else 0
  | .dn => if r+1<h then select h r A &&& nextMask h r a else 0
  | .w => if 0<r ∧ r+1<h then
      select h r A &&& mask h (r-1) 0 &&& nextMask h r a else 0

def send (h r : Nat) (A : Board) (a : Bool) (d : Dir) : Nat :=
  source h r A a d <<< (weight r d + 3^h)

def outSet (h r : Nat) (A : Board) (a : Bool) : Nat :=
  (if a then 0 else idleSet h r A) ||| send h r A a .v ||| send h r A a .u |||
    send h r A a .dn ||| send h r A a .w

def raw (h r : Nat) (A : Board) : Board := ⟨outSet h r A false, outSet h r A true⟩

variable {h r i j : Nat} {b a : Bool} {A : Board}

theorem selected (hr : r<h) (H : A.small h) :
    has (select h r A) i ↔ ∃ b, A.hit b i ∧ Both r i b := by
  rw [select,hand]
  constructor
  · rintro ⟨m,z⟩
    exact ⟨false,m,rfl,(mask_ok hr (by decide) (H false _ m)).mp z⟩
  · rintro ⟨b₀,m,e,z⟩; subst b₀
    exact ⟨m,(mask_ok hr (by decide) (H false _ m)).mpr z⟩

theorem opened_iff (hr : r<h) (H : A.small h) :
    has (opened h r A) i ↔ ∃ b, A.hit b i ∧ Free r i b := by
  rw [opened,hor,selected hr H]
  constructor
  · rintro (m | ⟨e,m,_,k⟩)
    · exact ⟨true,m,Or.inl rfl⟩
    · exact ⟨e,m,Or.inr k⟩
  · rintro ⟨b₀,m,f⟩
    cases b₀ with
    | false => exact .inr ⟨false,m,rfl,f.resolve_left (by decide)⟩
    | true => exact .inl m

theorem idleSet_iff (hr : r<h) (H : A.small h) :
    has (if a then 0 else idleSet h r A) j ↔ ∃ i b, A.hit b i ∧ Idle r i b j a := by
  constructor
  · cases a with
    | true => intro m;exact (no_zero _ m).elim
    | false =>
      change has (idleSet h r A) j → _
      rw [idleSet,hor,opened_iff hr H,hshr,hand,hor]
      rintro (⟨b₀,m,f⟩|⟨m,u⟩)
      · exact ⟨j,b₀,m,rfl,.inl ⟨f,rfl⟩⟩
      · have sm := H false _ m
        rw [mask_ok hr (by decide) sm,mask_ok hr (by decide) sm] at u
        exact ⟨_,false,m,rfl,.inr ⟨rfl,by omega,rfl⟩⟩
  · rintro ⟨i₀,b₀,m,e,u⟩
    subst a
    change has (idleSet h r A) j
    rw [idleSet,hor,opened_iff hr H,hshr,hand,hor]
    rcases u with ⟨f,rfl⟩|⟨bF,z,eq⟩
    · exact .inl ⟨b₀,m,f⟩
    · subst b₀;subst i₀
      have sm := H false _ m
      right; refine ⟨m,?_⟩
      rw [mask_ok hr (by decide) sm,mask_ok hr (by decide) sm]
      unfold digit at *
      omega

theorem next_iff (hr : r+1<h) (hi : i<cap h) :
    has (nextMask h r a) i ↔ digit i (r+1)<2 ∧ a=decide (digit i (r+1)=0) := by
  cases a <;> simp [nextMask,mask_ok hr (v:=0) (by decide) hi,mask_ok hr (v:=1) (by decide) hi] <;> omega

theorem source_iff (hr : r<h) (H : A.small h) (d : Dir) :
    has (source h r A a d) i ↔
      ∃ b, A.hit b i ∧ Permit h r i b d ∧ a=outcome r i d := by
  cases d with
  | v =>
    simp only [source,Permit,fits,outcome]
    split
    next e =>
      rw [hand,hand,opened_iff hr H]
      constructor
      · rintro ⟨⟨⟨b,m,f⟩,u⟩,v⟩
        have sm := H _ _ m
        exact ⟨b,m,⟨e.1,f,(mask_ok (by omega) (by decide) sm).mp u,
                           (mask_ok e.1 (by decide) sm).mp v⟩,e.2⟩
      · rintro ⟨b,m,⟨_,f,u,v⟩,_⟩
        have sm := H _ _ m
        exact ⟨⟨⟨b,m,f⟩,(mask_ok (by omega) (by decide) sm).mpr u⟩,
                         (mask_ok e.1 (by decide) sm).mpr v⟩
    next e =>
      exact ⟨fun z => (no_zero _ z).elim,fun ⟨_,_,⟨z,_⟩,b⟩ => (e ⟨z,b⟩).elim⟩
  | u =>
    simp only [source,Permit,fits,outcome]
    split
    next e =>
      rw [hand,selected hr H]
      constructor
      · rintro ⟨⟨b,m,f⟩,u⟩
        exact ⟨b,m,⟨e.1,f,(mask_ok (by omega) (by decide) (H _ _ m)).mp u⟩,e.2⟩
      · rintro ⟨b,m,⟨_,f,u⟩,_⟩
        exact ⟨⟨b,m,f⟩,(mask_ok (by omega) (by decide) (H _ _ m)).mpr u⟩
    next e =>
      exact ⟨fun z => (no_zero _ z).elim,fun ⟨_,_,⟨z,_⟩,b⟩ => (e ⟨z,b⟩).elim⟩
  | dn =>
    simp only [source,Permit,fits,outcome]
    split
    next e =>
      rw [hand,selected hr H]
      constructor
      · rintro ⟨⟨b,m,f⟩,u⟩
        obtain ⟨l,k⟩ := (next_iff e (H _ _ m)).mp u
        exact ⟨b,m,⟨e,f,l⟩,k⟩
      · rintro ⟨b,m,⟨_,f,u⟩,k⟩
        exact ⟨⟨b,m,f⟩,(next_iff e (H _ _ m)).mpr ⟨u,k⟩⟩
    next e =>
      exact ⟨fun z => (no_zero _ z).elim,fun ⟨_,_,⟨z,_⟩,_⟩ => (e z).elim⟩
  | w =>
    simp only [source,Permit,fits,outcome]
    split
    next e =>
      rw [hand,hand,selected hr H]
      constructor
      · rintro ⟨⟨⟨b,m,f⟩,u⟩,v⟩
        obtain ⟨l,k⟩ := (next_iff e.2 (H _ _ m)).mp v
        exact ⟨b,m,⟨e,f,(mask_ok (by omega) (by decide) (H _ _ m)).mp u,l⟩,k⟩
      · rintro ⟨b,m,⟨_,f,u,v⟩,k⟩
        exact ⟨⟨⟨b,m,f⟩,(mask_ok (by omega) (by decide) (H _ _ m)).mpr u⟩,
          (next_iff e.2 (H _ _ m)).mpr ⟨v,k⟩⟩
    next e =>
      exact ⟨fun z => (no_zero _ z).elim,fun ⟨_,_,⟨z,_⟩,_⟩ => (e z).elim⟩

theorem send_iff (hr : r<h) (H : A.small h) (d : Dir) :
    has (send h r A a d) j ↔
      ∃ i b, A.hit b i ∧ Permit h r i b d ∧ j=i+weight r d+3^h ∧ a=outcome r i d := by
  rw [send,hisol]
  constructor
  · rintro ⟨i₀,m,e⟩
    obtain ⟨b₀,n,f,z⟩ := (source_iff hr H d).mp m
    exact ⟨i₀,b₀,n,f,by omega,z⟩
  · rintro ⟨i₀,b₀,n,f,e,z⟩
    exact ⟨i₀,(source_iff hr H d).mpr ⟨b₀,n,f,z⟩,by omega⟩

theorem raw_iff (hr : r<h) (H : A.small h) :
    (raw h r A).hit a j ↔ ∃ i b, A.hit b i ∧ Move h r i b j a := by
  have e : (raw h r A).hit a j ↔ has (outSet h r A a) j := by cases a <;> rfl
  rw [e,outSet,hor,hor,hor,hor,idleSet_iff hr H,send_iff hr H,send_iff hr H,
      send_iff hr H,send_iff hr H]
  constructor
  · rintro ((((⟨i₀,b₀,m,v⟩|⟨i₀,b₀,m,v⟩)|⟨i₀,b₀,m,v⟩)|⟨i₀,b₀,m,v⟩)|⟨i₀,b₀,m,v⟩)
    · exact ⟨_,_,m,.inl v⟩
    · exact ⟨_,_,m,.inr ⟨.v,v⟩⟩
    · exact ⟨_,_,m,.inr ⟨.u,v⟩⟩
    · exact ⟨_,_,m,.inr ⟨.dn,v⟩⟩
    · exact ⟨_,_,m,.inr ⟨.w,v⟩⟩
  · rintro ⟨i₀,b₀,m,id|⟨d,v⟩⟩
    · exact .inl (.inl (.inl (.inl ⟨_,_,m,id⟩)))
    · cases d with
      | v => exact .inl (.inl (.inl (.inr ⟨_,_,m,v⟩)))
      | u => exact .inl (.inl (.inr ⟨_,_,m,v⟩))
      | dn => exact .inl (.inr ⟨_,_,m,v⟩)
      | w => exact .inr ⟨_,_,m,v⟩

end Strip
