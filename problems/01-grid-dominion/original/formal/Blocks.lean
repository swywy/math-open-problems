import Glue

/-! Explicit classification of every minimum set. Integer masks have bit
r-1 set for row r. In particular 5 denotes rows 1 and 3, not row 5.
These tiny block checks use kernel reduction, not native_decide. -/

namespace Grid

def start5 (d l : Bool) : Word 5 :=
  (if l then [4,17] else if d then [20,1] else [5,16]) ++
  (if d then [8,2] else [2,8])

def rule5 : Rule 5 5 6 where
  first d := if d then 20 else 5
  part d l := start5 d l ++ [if d then 16 else 1]
  last d l r := start5 d l ++
    (if r then [17,4] else if d then [16,5] else [1,20])
  size_part := by decide
  size_last := by decide
  cover_part := by decide
  cover_last := by decide
  head_part := by decide
  head_last := by decide

def rule6 : Rule 6 7 10 where
  first d := if d then 20 else 10
  part d _ := if d then [20,1,40,2,16,5,32] else [10,32,5,16,2,40,1]
  last d _ _ := if d then [20,1,40,2,16,5,32,10] else [10,32,5,16,2,40,1,20]
  size_part := by decide
  size_last := by decide
  cover_part := by decide
  cover_last := by decide
  head_part := by decide
  head_last := by decide

def rule7 : Rule 7 3 5 where
  first d := if d then 34 else 20
  part d _ := if d then [34,8,65] else [20,65,8]
  last d _ _ := if d then [34,8,65,20] else [20,65,8,34]
  size_part := by decide
  size_last := by decide
  cover_part := by decide
  cover_last := by decide
  head_part := by decide
  head_last := by decide

def extra : List (Word 5) :=
  [[4,17,4,1,24,2], [2,24,1,4,17,4], [4,17,4,16,3,8],
   [8,3,16,4,17,4], [4,17,4,4,17,4]]

abbrev Switches := Bool × Bool × Bool

def settings : List Switches :=
  [(false,false,false), (false,false,true), (false,true,false), (false,true,true),
   (true,false,false), (true,false,true), (true,true,false), (true,true,true)]

def words5 (j : Nat) :=
  settings.map (fun s => rule5.chain j s.1 s.2.1 s.2.2) ++
    (if j = 0 then extra else [])

def words2 {m p q : Nat} (R : Rule m p q) (j : Nat) :=
  [R.chain j false false false, R.chain j true false false]

theorem unique2 {m p q : Nat} (R : Rule m p q) (j : Nat)
    (ne : R.first false ≠ R.first true) : (words2 R j).Nodup := by
  obtain ⟨v,h⟩ := R.start j false false
  obtain ⟨w,g⟩ := R.start j true false
  simp [words2,h,g,ne]

theorem works2 {m p q : Nat} (R : Rule m p q) (j : Nat) :
    ∀ w ∈ words2 R j,
      w.length = p*(j+1)+1 ∧ dominates w ∧ weight w = q*(j+1)+2 := by
  intro w hw
  simp only [words2,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl <;> exact R.sound j _ _ _

theorem exact2 {m p q : Nat} (R : Rule m p q) (j : Nat)
    (ne : R.first false ≠ R.first true)
    (dom : Dominion m (p*(j+1)+1) (q*(j+1)+2) 2) :
    ∀ w, w ∈ words2 R j ↔
      w.length = p*(j+1)+1 ∧ dominates w ∧ weight w = q*(j+1)+2 := by
  exact exhaustive dom _ (unique2 R j ne) rfl (works2 R j)

theorem final_switch (j : Nat) (d l r : Bool) :
    (rule5.chain j d l r).getLast? = some (4 : BitVec 5) ↔ r = true := by
  induction j generalizing d l with
  | zero => cases d <;> cases l <;> cases r <;> decide
  | succ j ih =>
    rw [Rule.chain,List.getLast?_append]
    obtain ⟨v,h⟩ := rule5.start j (!d) r
    specialize ih (!d) false
    rw [h,List.getLast?_cons] at ih ⊢
    exact ih

def decode (w : Word 5) : Switches := (w[2]? == some 8, w.head? == some 4,
                                       w.getLast? == some 4)

theorem decode_chain (j : Nat) (d l r : Bool) :
    decode (rule5.chain j d l r) = (d,l,r) := by
  have er : ((rule5.chain j d l r).getLast? == some 4) = r := by
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq,final_switch]
  unfold decode
  rw [er]
  cases j with
  | zero => cases d <;> cases l <;> cases r <;> decide
  | succ j => rw [Rule.chain]; cases d <;> cases l <;> rfl

theorem unique5 (j : Nat) : (words5 j).Nodup := by
  cases j with
  | zero => decide
  | succ j =>
    simp only [words5, Nat.succ_ne_zero, if_false, List.append_nil]
    rw [List.Nodup,List.pairwise_map]
    apply (show settings.Nodup by decide).imp
    intro a b ne eq
    have h := congrArg decode eq
    rw [decode_chain,decode_chain] at h
    exact ne h

theorem extra_ok : ∀ w ∈ extra, w.length = 6 ∧ dominates w ∧ weight w = 8 := by
  have h : ∀ w ∈ extra, w.length = 6 ∧ valid 0 w = true ∧ weight w = 8 := by decide
  intro w hw
  have ok := h w hw
  rw [valid_iff] at ok
  exact ok

theorem size5 (j : Nat) :
    (words5 j).length = (if j+1 = 1 then 13 else 8) := by
  cases j <;> simp [words5,settings,extra]

theorem works5 (j : Nat) :
    ∀ w ∈ words5 j, w.length = 5*(j+1)+1 ∧ dominates w ∧ weight w = 6*(j+1)+2 := by
  intro w hw
  rw [words5,List.mem_append] at hw
  rcases hw with hw | hw
  · obtain ⟨s,_,rfl⟩ := List.mem_map.mp hw
    exact rule5.sound j _ _ _
  · split at hw
    next h => subst j; exact extra_ok w hw
    next => simp at hw

#print axioms Rule.sound
#print axioms unique5

end Grid
