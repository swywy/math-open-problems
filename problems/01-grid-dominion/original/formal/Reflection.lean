import Scan

/-! Connect the compact finite checks to the grid predicates. No imported
numbers, application-specific conjectures, or external evaluation here. -/

namespace Grid.Energy
variable {m p q pops h c : Nat} {A B : Pot m}

def massOK (m pops : Nat) :=
  (cols m).all (fun y => mass pops y.toNat == pop y)

theorem gap_ok (x r : BitVec m) :
    (holes x r).toNat = gap m x.toNat &&& (2^m-1-r.toNat) := by
  simp only [holes,vertical,BitVec.toNat_and,BitVec.toNat_not,BitVec.toNat_or,
    BitVec.toNat_shiftLeft,BitVec.toNat_ushiftRight,gap]

theorem check_lower (hm : massOK m pops = true) (rows : Rows p q pops A B)
    (s t : State m) (hl : link s t) (hp : 0 < val A s) :
    0 < val B t ∧ val B t + q ≤ val A s + p*pop t.1 := by
  rcases s with ⟨x,u⟩
  rcases t with ⟨y,v⟩
  change u &&& (~~~y) = 0 ∧ holes y x = v at hl
  obtain ⟨hlink,rfl⟩ := hl
  have hx : x.toNat < 2^m := x.toFin.isLt
  have hu : u.toNat < 2^m := u.toFin.isLt
  have hy : y.toNat < 2^m := y.toFin.isLt
  have he : u.toNat &&& (2^m-1-y.toNat) = 0 := by
    have hn := congrArg BitVec.toNat hlink
    rw [BitVec.toNat_and, BitVec.toNat_not] at hn
    exact hn
  have mass_y := List.all_eq_true.mp hm y (mem_cols y)
  rw [beq_iff_eq] at mass_y
  have hru := allBelow_spec (rows x.toNat (Nat.zero_le _) hx) u.toNat hu
  change 0 < getByte m A.code x.toNat u.toNat at hp
  dsimp only at hru
  rw [if_neg (by simpa only [beq_iff_eq] using Nat.ne_of_gt hp)] at hru
  have hry := allBelow_spec hru y.toNat hy
  rw [if_pos (beq_iff_eq.mpr he), Bool.and_eq_true] at hry
  rw [bne_iff_ne,decide_eq_true_eq,mass_y,← gap_ok] at hry
  exact ⟨Nat.pos_of_ne_zero hry.1, hry.2⟩

def countOK (p q : Nat) (A B : Pot m) : Bool :=
  A.marks.all (fun s =>
    (cols m).all (fun y =>
      let t : State m := (y, holes y s.1)
      if tight p q A B t s then
        decide (A.marks.countP (tight p q A B t) ≤ B.marks.count t)
      else true))

theorem step_of_checks (hm : massOK m pops = true) (rows : Rows p q pops A B)
    (hc : countOK p q A B = true) : Step p q A B := by
  refine ⟨check_lower hm rows, ?_⟩
  intro t
  by_cases ha : 0 < A.marks.countP (tight p q A B t)
  · obtain ⟨s,hs,he⟩ := List.countP_pos_iff.mp ha
    have ht : (t.1, holes t.1 s.1) = t := by
      have l := (of_decide_eq_true he).1
      rw [l.2]
    have h1 := List.all_eq_true.mp hc s hs
    have h2 := List.all_eq_true.mp h1 t.1 (mem_cols _)
    dsimp only at h2
    rw [ht, if_pos he, decide_eq_true_eq] at h2
    exact h2
  · omega

def endOK (h c : Nat) (A : Pot m) : Bool :=
  (cols m).all (fun x =>
    decide (0 < val A (x,0) → h ≤ val A (x,0))) &&
    decide (A.marks.countP (terminal h A) ≤ c)

theorem end_of_check (he : endOK h c A = true) : End h c A := by
  rw [endOK,Bool.and_eq_true,decide_eq_true_eq] at he
  refine ⟨?_,he.2⟩
  rintro ⟨x,u⟩ h0
  change u = 0 at h0
  subst u
  exact of_decide_eq_true (List.all_eq_true.mp he.1 x (mem_cols x))

end Grid.Energy
