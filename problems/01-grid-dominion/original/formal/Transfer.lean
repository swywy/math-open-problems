import Paths
import Score

/-! Executable tables, their correspondence with all legal words, and the
induction extending a single full-table equality to infinitely many lengths. -/

namespace Grid

variable {m : Nat} {α : Type}
abbrev Square (m : Nat) (α : Type) := Vector (Vector α (2^m)) (2^m)
abbrev Table (m : Nat) := Square m Score

def tabulate (f : State m → α) : Square m α :=
  Vector.ofFn (fun i => Vector.ofFn (fun j => f (BitVec.ofFin i, BitVec.ofFin j)))

def entry (T : Square m α) (s : State m) : α :=
  T[s.1.toFin.val]'s.1.toFin.isLt |>.get s.2.toFin

@[simp] theorem entry_tabulate (f : State m → α) (s : State m) :
    entry (tabulate f) s = f s := by
  change (tabulate f)[s.1.toFin.val][s.2.toFin.val] = f s
  simp only [tabulate, Vector.getElem_ofFn]

theorem square_ext (A B : Square m α) (h : ∀ s, entry A s = entry B s) : A = B := by
  apply Vector.ext
  intro i hi
  apply Vector.ext
  intro j hj
  exact h (BitVec.ofFin ⟨i,hi⟩, BitVec.ofFin ⟨j,hj⟩)

def arcs (m : Nat) : Square m (List (State m)) :=
  let all := states m
  tabulate (fun t => if possible t then all.filter (fun s => decide (link s t)) else [])

theorem arcs_spec (t : State m) :
    entry (arcs m) t = if possible t then preds t else [] := by
  unfold arcs
  rw [entry_tabulate]
  rfl

def seed (m : Nat) : Table m :=
  tabulate (fun t => if t = (0,0) then some (0,1) else none)

def advance (A : Square m (List (State m))) (T : Table m) : Table m :=
  tabulate (fun t => pay (pop t.1) (collect (entry A t) (entry T)))

def iterate (A : Square m (List (State m))) : Nat → Table m
  | 0 => seed m
  | n+1 => advance A (iterate A n)

def T (m n : Nat) : Table m := iterate (arcs m) n

def finish (D : Table m) := collect (finals m) (entry D)

def answer (m n : Nat) := finish (T m n)

theorem entry_spec (n : Nat) (t : State m) :
    entry (T m n) t = summary (paths n t) := by
  induction n generalizing t with
  | zero =>
    change entry (seed m) t = _
    rw [seed, entry_tabulate, paths]
    split <;> rfl
  | succ n ih =>
    change entry (advance (arcs m) (T m n)) t = _
    rw [advance, entry_tabulate, arcs_spec, paths]
    split
    next h =>
      rw [summary_extend, summary_flatMap]
      have e : entry (T m n) = (fun a => summary (paths n a)) := funext ih
      rw [e]
    next h => rfl

theorem answer_spec (m n : Nat) : answer m n = summary (complete m n) := by
  unfold answer finish complete
  rw [summary_flatMap]
  have e : entry (T m n) = (fun a => summary (paths n a)) := funext (entry_spec n)
  rw [e]

theorem exact_count {n g z : Nat} (h : answer m n = some (g,z))
    (pos : 0 < z) (lt : z < cap) : Dominion m n g z := by
  rw [answer_spec] at h
  obtain ⟨lb,cnt⟩ := summary_spec _ _ _ h
  refine ⟨fun w l d => lb w ((mem_complete _ _).mpr ⟨l,d⟩),pos,?_⟩
  refine ⟨(complete m n).filter (fun w => weight w == g),
    (complete_nodup m n).filter _, ?_, ?_⟩
  · unfold multiplicity at cnt
    rw [List.countP_eq_length_filter] at cnt
    omega
  · intro w
    simp only [List.mem_filter, mem_complete, beq_iff_eq, and_assoc]

def translate (q : Nat) (D : Table m) : Table m :=
  tabulate (fun s => pay q (entry D s))

theorem entry_translate (D : Table m) (q : Nat) :
    entry (translate q D) = fun a => pay q (entry D a) := by
  funext a
  rw [translate,entry_tabulate]

theorem advance_translate (A : Square m (List (State m))) (D : Table m) (q : Nat) :
    advance A (translate q D) = translate q (advance A D) := by
  apply square_ext
  intro s
  simp only [advance, entry_translate, entry_tabulate]
  rw [pay_comm q, pay_collect q]

theorem finish_translate (D : Table m) (q : Nat) :
    finish (translate q D) = pay q (finish D) := by
  unfold finish
  rw [entry_translate,pay_collect]

theorem periodic {b p q : Nat} (h : T m (b + p) = translate q (T m b))
    (n : Nat) (hn : b ≤ n) : T m (n + p) = translate q (T m n) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction j with
  | zero => exact h
  | succ j ih =>
    rw [Nat.add_succ, Nat.succ_add]
    change advance (arcs m) (T m (b+j+p)) = translate q (advance (arcs m) (T m (b+j)))
    rw [ih,advance_translate]

theorem periodic_answer {b p q : Nat} (h : T m (b+p) = translate q (T m b))
    (n : Nat) (hn : b ≤ n) : answer m (n+p) = pay q (answer m n) := by
  unfold answer
  rw [periodic h n hn, finish_translate]

end Grid
