import Geometry

/-! Derive the five local possibilities from geometric nonintersection. The extra
    Boolean distinguishes an occupied second slot from an occupied first slot
    when the current trit is one. Other rows cannot have that ambiguity. -/
namespace Strip
variable {h t : Nat} {P : List Tile}

def Free (r i : Nat) (b : Bool) : Prop := b = true ∨ digit i r = 0

def Both (r i : Nat) (b : Bool) : Prop := b = false ∧ digit i r = 0

def Permit (h r i : Nat) (b : Bool) (d : Dir) : Prop :=
  fits h r d ∧ match d with
  | .v => Free r i b ∧ digit i (r+1)=0 ∧ digit i (r+2)=0
  | .u => Both r i b ∧ digit i (r-1)=0
  | .dn => Both r i b ∧ digit i (r+1)<2
  | .w => Both r i b ∧ digit i (r-1)=0 ∧ digit i (r+1)<2

def weight (r : Nat) : Dir → Nat
  | .v => 2*3^(r+1) + 3^(r+2)
  | .u => 2*3^r + 3^(r-1)
  | .dn => 2*3^r + 3^(r+1)
  | .w => 3^(r-1) + 3^r + 3^(r+1)

def outcome (r i : Nat) : Dir → Bool
  | .v | .u => false
  | .dn | .w => decide (digit i (r+1)=0)

def Idle (r i : Nat) (b : Bool) (j : Nat) (a : Bool) : Prop :=
  a=false ∧ ((Free r i b ∧ j=i) ∨ (b=false ∧ digit i r ≠ 0 ∧ i=3^r+j))

def Move (h r i : Nat) (b : Bool) (j : Nat) (a : Bool) : Prop :=
  Idle r i b j a ∨
  ∃ d, Permit h r i b d ∧ j=i+weight r d+3^h ∧ a=outcome r i d

def pos (h t : Nat) (P : List Tile) (q : Nat) :=
  mass h t (occ h P) + q*3^h

theorem pos_digit (P : List Tile) (t q : Nat) {i : Nat} (hi : i < h) :
    digit (pos h t P q) i = digit (mass h t (occ h P)) i :=
  digit_add_hi hi _ _

theorem current_free (hh : 3 ≤ h) (H : Past h t P) (q : Nat) :
    Free (t%h) (pos h t P q) (flag h t (occ h P)) ↔ t ∉ occ h P := by
  have hw : 0<h := by omega
  rw [Free,pos_digit _ _ _ (Nat.mod_lt t hw),(H.digits hh).2 t (by omega) (by omega)]
  by_cases a : t ∈ occ h P <;> by_cases b : t+h ∈ occ h P <;> simp [flag,bit,a,b]

theorem both_free (hh : 3 ≤ h) (H : Past h t P) (q : Nat) :
    Both (t%h) (pos h t P q) (flag h t (occ h P)) ↔
    t ∉ occ h P ∧ t+h ∉ occ h P := by
  have hw : 0<h := by omega
  rw [Both,pos_digit _ _ _ (Nat.mod_lt t hw),(H.digits hh).2 t (by omega) (by omega)]
  by_cases a : t ∈ occ h P <;> by_cases b : t+h ∈ occ h P <;> simp [flag,bit,a,b]

theorem other_digit (hh : 3 ≤ h) (H : Past h t P) (q : Nat) {j : Nat}
    (hj : t < j) (hj' : j < t+h) :
    (digit (pos h t P q) (j%h) = 0 ↔ j ∉ occ h P) ∧
    (digit (pos h t P q) (j%h) < 2 ↔ j+h ∉ occ h P) := by
  rw [pos_digit _ _ _ (Nat.mod_lt j (by omega)),(H.digits hh).2 _ (by omega) hj']
  by_cases a : j+h ∈ occ h P
  · have b := H.nogap hh hj a
    simp [bit,a,b]
  · by_cases b : j ∈ occ h P <;> simp [bit,a,b]

theorem mod_next {k : Nat} (e : t%h+k<h) : (t+k)%h=t%h+k :=
  (Nat.mod_add_mod ..).symm.trans (Nat.mod_eq_of_lt e)

theorem mod_prev (hh : 3 ≤ h) (e : 0<t%h) : (t+h-1)%h=t%h-1 := by
  have ht : 1 ≤ t := by
    by_cases z : t=0
    · simp [z] at e
    · omega
  have hx := Nat.mod_add_div t h
  have hy := Nat.mod_lt t (show h>0 by omega)
  rw [show t+h-1=t-1+h by omega, Nat.add_mod_right,
      show t-1=t%h-1+h*(t/h) by omega,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega)]

theorem right_digits (hh : 3 ≤ h) (H : Past h t P) (q : Nat) (e : t%h+1<h) :
    (digit (pos h t P q) (t%h+1)=0 ↔ t+1 ∉ occ h P) ∧
    (digit (pos h t P q) (t%h+1)<2 ↔ t+h+1 ∉ occ h P) := by
  rw [← mod_next e,show t+h+1=t+1+h by omega]
  exact other_digit hh H q (by omega) (by omega)

theorem prev_digit (hh : 3 ≤ h) (H : Past h t P) (q : Nat) (e : 0<t%h) :
    (digit (pos h t P q) (t%h-1)=0 ↔ t+h-1 ∉ occ h P) := by
  rw [← mod_prev hh e]
  exact (other_digit hh H q (j:=t+h-1) (by omega) (by omega)).1

theorem permit_iff (hh : 3 ≤ h) (H : Past h t P) (q : Nat) (d : Dir) :
    Permit h (t%h) (pos h t P q) (flag h t (occ h P)) d ↔ Can h t (occ h P) d := by
  have far : t+2*h ∉ occ h P := fun e => Nat.lt_irrefl _ (H.bound hh _ e)
  unfold Permit Can
  apply and_congr_right
  intro e
  cases d <;> simp only [fits] at e
  · have b := (other_digit hh H q (j:=t+2) (by omega) (by omega)).1
    rw [mod_next e] at b
    simp only [current_free hh H, (right_digits hh H q (by omega)).1,
      b,cells,List.forall_mem_cons]
    have u := H.nogap hh (j:=t+1) (by omega)
    rw [show t+1+h=t+h+1 by omega] at u
    exact ⟨fun ⟨l,m,r⟩ => ⟨l,m,r,fun z => m (u z),by simp⟩,fun ⟨l,m,r,_⟩ => ⟨l,m,r⟩⟩
  · simp [cells,both_free hh H,prev_digit hh H q e,far,and_assoc]
  · simp [cells,both_free hh H,(right_digits hh H q e).2,far,and_assoc]
  · simp [cells,both_free hh H,prev_digit hh H q e.1,(right_digits hh H q e.2).2,
      and_assoc,and_comm]

theorem weight_eq (hh : 3 ≤ h) (d : Dir) (e : fits h (t%h) d) :
    mass h (t+1) (cells h (t,d)) = weight (t%h) d := by
  have a : (t+h)%h=t%h := Nat.add_mod_right t h
  have b : (t+2*h)%h=t%h := by
    rw [Nat.mul_comm 2, Nat.add_mul_mod_self_left]
  have c : (t+h+1)%h=(t+1)%h := by
    rw [show t+h+1=t+1+h by omega, Nat.add_mod_right]
  have x : t+1 ≤ t+h := by omega
  have y : t+1 ≤ t+h-1 := by omega
  have z : t+1 ≤ t+2*h := by omega
  cases d <;> simp only [fits] at e
  · simp [mass,cells,weight,Nat.not_succ_le_self,c,mod_next (show t%h+1<h by omega),mod_next e]
    <;> omega
  · simp [mass,cells,weight,Nat.not_succ_le_self,a,b,x,y,z,mod_prev hh e] <;> omega
  · simp [mass,cells,weight,Nat.not_succ_le_self,a,b,x,z,c,mod_next e] <;> omega
  · simp [mass,cells,weight,Nat.not_succ_le_self,a,c,x,y,mod_next e.2,mod_prev hh e.1] <;> omega

theorem advance_pos (hh : 3 ≤ h) (H : Past h t P) (q : Nat) {d : Dir}
    (C : Can h t (occ h P) d) :
    pos h (t+1) ((t,d)::P) (q+1) = pos h t P q + weight (t%h) d + 3^h := by
  have e := mass_step H.nd h t
  rw [if_neg (C.2 t (first_mem _)),Nat.add_zero] at e
  unfold pos
  change mass h (t+1) (cells h (t,d) ++ occ h P) + _ = _
  rw [mass_append,weight_eq hh d C.1,e,Nat.succ_mul]
  omega

theorem idle_flag (hh : 3 ≤ h) (H : Past h t P) :
    flag h (t+1) (occ h P)=false := by
  simp only [flag, decide_eq_false_iff_not]
  exact fun ⟨a,b⟩ => a (H.nogap hh (by omega) b)

theorem advance_flag (hh : 3 ≤ h) (H : Past h t P) (q : Nat) {d : Dir}
    (C : Can h t (occ h P) d) :
    flag h (t+1) (occ h ((t,d)::P)) = outcome (t%h) (pos h t P q) d := by
  have e := C.1
  have G := H.nogap hh (j:=t+1) (by omega)
  rw [show t+1+h=t+h+1 by omega] at G
  change flag h (t+1) (cells h (t,d) ++ occ h P) = _
  have n₁ : t+1≠t+h := by omega
  have n₂ : t+1≠t+h-1 := by omega
  have n₃ : t+1≠t+2*h := by omega
  have n₄ : t+1≠t+h+1 := by omega
  cases d <;> simp only [fits] at e
  · simp [flag,cells,outcome]
  · simp only [flag,cells,outcome,List.mem_append,List.mem_cons,List.not_mem_nil,
        show t+1+h=t+h+1 by omega,decide_eq_false_iff_not]
    rintro ⟨ne,u⟩
    apply ne; right; apply G; rcases u with u|u
    · rcases u with u|u|u|u|u <;> first | contradiction | omega
    · exact u
  · simp only [flag,cells,outcome,List.mem_append,List.mem_cons,List.not_mem_nil,
        show t+1+h=t+h+1 by omega,(right_digits hh H q e).1]
    simp only [n₁,n₃,n₄,show t+1≠t by omega,false_or,or_false,eq_self,true_or,or_true,and_true]
  · simp only [flag,cells,outcome,List.mem_append,List.mem_cons,List.not_mem_nil,
        show t+1+h=t+h+1 by omega,(right_digits hh H q e.2).1]
    simp only [n₁,n₂,n₄,show t+1≠t by omega,false_or,or_false,eq_self,true_or,or_true,and_true]

theorem idle_iff (hh : 3 ≤ h) (H : Past h t P) (q j : Nat) (a : Bool) :
    Idle (t%h) (pos h t P q) (flag h t (occ h P)) j a ↔
    a=flag h (t+1) (occ h P) ∧ j=pos h (t+1) P q := by
  rw [Idle, idle_flag hh H, current_free hh H]
  have e := mass_step H.nd h t
  by_cases x : t ∈ occ h P
  · have b : flag h t (occ h P)=false := by simp [flag,x]
    have v : digit (pos h t P q) (t%h) ≠ 0 :=
      fun l => (current_free hh H q).mp (.inr l) x
    simp only [if_pos x] at e
    apply and_congr_right; intro _
    constructor
    · rintro (⟨f,_⟩|⟨_,_,l⟩)
      · exact (f x).elim
      · unfold pos at *; omega
    · intro eq
      exact .inr ⟨b,v,by unfold pos at *; omega⟩
  · have v := (current_free hh H q).mpr x
    simp only [Free] at v
    have z : ¬(flag h t (occ h P) = false ∧ digit (pos h t P q) (t%h) ≠ 0 ∧
        pos h t P q = 3^(t%h) + j) := by
      rintro ⟨b,u,_⟩
      simp [b,u] at v
    rw [if_neg x,Nat.add_zero] at e
    apply and_congr_right; intro _
    rw [or_iff_left z,and_iff_right x]
    unfold pos;rw [e]
end Strip
