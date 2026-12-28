import Paths
import Glue

/-! A second proof method. No clipped counts, dynamic programming tables,
or compiled evaluation are required by this development.

An entry H is an unsigned byte. Zero rules the state out. Otherwise
H + q*n bounds 32 + p*weight from below, and each occurrence of the state
in marks allows one word attaining equality. In this development the
parameters p and q are twice the period and increment in the main proof.
-/

namespace Grid.Energy

variable {m : Nat}

structure Pot (m : Nat) where
  code : Nat
  marks : List (State m)

def row (m code x : Nat) := (code >>> (8*2^m*x)) % (1 <<< (8*2^m))
def getByte (m code x u : Nat) := (row m code x >>> (8*u)) % 256
def val (A : Pot m) (s : State m) := getByte m A.code s.1.toNat s.2.toNat

def hit (p q n h : Nat) (w : Word m) : Bool :=
  decide (32 + p*weight w = h + q*n)

def Bound (p q n : Nat) (A : Pot m) : Prop :=
  ∀ s : State m,
    (∀ w ∈ paths n s, 0 < val A s ∧ val A s + q*n ≤ 32 + p*weight w) ∧
    (paths n s).countP (hit p q n (val A s)) ≤ A.marks.count s

def tight (p q : Nat) (A B : Pot m) (t s : State m) : Bool :=
  decide (link s t ∧ val A s + p*pop t.1 = val B t + q)

def Step (p q : Nat) (A B : Pot m) : Prop :=
  (∀ s t, link s t → 0 < val A s →
    0 < val B t ∧ val B t + q ≤ val A s + p*pop t.1) ∧
  (∀ t, A.marks.countP (tight p q A B t) ≤ B.marks.count t)

def terminal (h : Nat) (A : Pot m) (s : State m) : Bool :=
  decide (s.2 = 0 ∧ val A s = h)

def End (h c : Nat) (A : Pot m) : Prop :=
  (∀ s : State m, s.2 = 0 → 0 < val A s → h ≤ val A s) ∧
  A.marks.countP (terminal h A) ≤ c

theorem mono_count {α : Type} {f g : α → Bool} {l : List α}
    (h : ∀ x ∈ l, f x = true → g x = true) : l.countP f ≤ l.countP g := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons x l ih =>
    have a := h x List.mem_cons_self
    have b := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    rw [List.countP_cons,List.countP_cons]
    exact Nat.add_le_add b (by split <;> simp_all)

theorem take_out {α : Type} [BEq α] [LawfulBEq α] (a : α) (p : α → Bool)
    (l : List α) :
    l.countP p = (if p a then l.count a else 0) +
                 (l.filter (fun x => x != a)).countP p := by
  induction l with
  | nil => simp
  | cons b l ih =>
    by_cases h : b = a
    · subst b
      cases hp : p a <;>
        simp [List.countP_cons,List.count_cons,hp] at * <;> omega
    · cases hp : p a <;>
        simp [List.countP_cons,List.count_cons,hp,h] at * <;> omega

/-- Partition by states. No mark can be counted for two different states. -/
theorem partition_count {α β : Type} [BEq α] [LawfulBEq α]
    (ss : List α) (L : List α) (f : α → List β) (ok : β → Bool) (keep : α → Bool)
    (nd : ss.Nodup) (ub : ∀ s ∈ ss,
      (f s).countP ok ≤ if keep s then L.count s else 0) :
    (ss.flatMap f).countP ok ≤ L.countP keep := by
  induction ss generalizing L with
  | nil => simp
  | cons s ss ih =>
    obtain ⟨notin,nd'⟩ := List.nodup_cons.mp nd
    rw [List.flatMap_cons,List.countP_append,take_out s keep L]
    refine Nat.add_le_add (ub _ List.mem_cons_self) (ih _ nd' ?_)
    intro t ht
    have hst : s ≠ t := by rintro rfl; exact notin ht
    have h := take_out s (fun x => x == t) L
    simp only [← List.count_eq_countP, beq_eq_false_iff_ne.mpr hst, Bool.false_eq_true,
      if_false, Nat.zero_add] at h
    rw [← h]
    exact ub t (List.mem_cons_of_mem s ht)

theorem small_count {α : Type} {l : List α} {f g : α → Bool} (b : Bool) (c : Nat)
    (orig : l.countP g ≤ c) (h : ∀ x ∈ l, f x = true → b = true ∧ g x = true) :
    l.countP f ≤ if b then c else 0 := by
  split
  next => exact Nat.le_trans (mono_count (fun x hx e => (h x hx e).2)) orig
  next h' =>
    have he := (List.countP_eq_zero (l := l) (p := f)).mpr
      (fun x hx e => h' (h x hx e).1)
    simp [he]

theorem init (p q : Nat) (A : Pot m)
    (hv : val A (0,0) = 32) (hc : 1 ≤ A.marks.count (0,0)) : Bound p q 0 A := by
  intro s
  by_cases hs : s = (0,0)
  · subst s
    rw [paths,if_pos rfl,hv]
    simpa [List.countP_cons,hit,weight] using hc
  · rw [paths,if_neg hs]; simp

theorem forward {p q n : Nat} {A B : Pot m} (h : Bound p q n A)
    (step : Step p q A B) : Bound p q (n+1) B := by
  intro t
  rw [paths]
  split
  next =>
    constructor
    · intro w hw
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hw
      obtain ⟨s,hs,hu⟩ := List.mem_flatMap.mp hu
      have ⟨ha,he⟩ := (h s).1 u hu
      have ⟨hb,hs'⟩ := step.1 s t ((mem_preds _ _).mp hs).2 ha
      rw [weight,Nat.mul_add p,Nat.mul_succ q]
      exact ⟨hb,by omega⟩
    · rw [List.countP_map]
      refine Nat.le_trans (partition_count (preds t) A.marks (paths n) _
        (tight p q A B t) ((states_nodup m).filter _) ?_) (step.2 t)
      intro s hs
      apply small_count _ _ (h s).2
      intro u hu hu'
      have ⟨ha,he⟩ := (h s).1 u hu
      have hl := ((mem_preds _ _).mp hs).2
      have hs' := (step.1 s t hl ha).2
      simp only [Function.comp_apply,hit,decide_eq_true_eq,weight,Nat.mul_add,
        Nat.mul_succ] at hu'
      simp only [tight,hit,decide_eq_true_eq]
      exact ⟨⟨hl,by omega⟩,by omega⟩
  next => simp

theorem sustain {p q b : Nat} {A : Pot m} (base : Bound p q b A)
    (loop : Step p q A A) (n : Nat) (hb : b ≤ n) : Bound p q n A := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hb
  clear hb
  induction j with
  | zero => exact base
  | succ j ih => exact forward ih loop

end Grid.Energy

namespace Grid.Energy
variable {m n g z p q h : Nat} {A : Pot m}

/-- A lower bound on size, and an upper bound on the number attaining it. -/
def Limit (m n g z : Nat) : Prop :=
  (∀ w : Word m, w.length = n → dominates w → g ≤ weight w) ∧
  (complete m n).countP (fun w => weight w == g) ≤ z

theorem obtain_limit (hb : Bound p q n A) (he : End h z A)
    (hp : 0 < p) (eq : 32+p*g = h + q*n) : Limit m n g z := by
  constructor
  · intro w hw hd
    have hm := (mem_complete _ _).mpr ⟨hw,hd⟩
    obtain ⟨s,hs,hu⟩ := List.mem_flatMap.mp hm
    obtain ⟨ha,hl⟩ := (hb s).1 w hu
    have hf := he.1 _ ((mem_finals _).mp hs).2 ha
    apply Nat.le_of_mul_le_mul_left _ hp
    omega
  · unfold complete
    refine Nat.le_trans (partition_count _ A.marks (paths n) _ (terminal h A)
      ((states_nodup m).filter _) ?_) he.2
    intro s hs
    apply small_count _ _ (hb s).2
    intro w hw hwt
    have z' := ((mem_finals _).mp hs).2
    have ⟨ha,hl⟩ := (hb s).1 w hw
    have hf := he.1 _ z' ha
    rw [beq_iff_eq] at hwt
    rw [hwt] at hl
    simp only [terminal,hit,decide_eq_true_eq,hwt]
    exact ⟨⟨z',by omega⟩,by omega⟩

theorem sharp (lim : Limit m n g z) (l : List (Word m))
    (hn : l.Nodup) (len : l.length = z) (pos : 0 < z)
    (ok : ∀ w ∈ l, w.length = n ∧ dominates w ∧ weight w = g) :
    Dominion m n g z := by
  obtain ⟨lb,ub⟩ := lim
  rw [List.countP_eq_length_filter] at ub
  have ht : ∀ w, w ∈ (complete m n).filter (fun w => weight w == g) ↔
      w.length = n ∧ dominates w ∧ weight w = g := by
    intro w
    rw [List.mem_filter,mem_complete,beq_iff_eq,and_assoc]
  have le := nodup_size l _ hn (fun w hw => (ht w).mpr (ok w hw))
  refine ⟨lb, pos, _, (complete_nodup m n).filter _, ?_, ht⟩
  omega

end Grid.Energy
