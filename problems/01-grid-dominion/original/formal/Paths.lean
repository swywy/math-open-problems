import Grid

/-! A proof-only enumeration, with no dynamic programming, pruning by cost,
or truncation. Each partial word must occur in exactly its own state. -/

namespace Grid
variable {m : Nat}

def cols (m : Nat) : List (BitVec m) := List.ofFn (BitVec.ofFin (w := m))

theorem mem_cols (x : BitVec m) : x ∈ cols m :=
  List.mem_ofFn.mpr ⟨x.toFin, rfl⟩

theorem cols_nodup (m : Nat) : (cols m).Nodup := by
  unfold cols List.Nodup
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hlt heq
  rw [List.getElem_ofFn, List.getElem_ofFn] at heq
  have h : i = j := congrArg BitVec.toNat heq
  omega

def states (m : Nat) : List (State m) :=
  ((cols m).flatMap (fun x => (cols m).map (x, ·))).filter (fun s => decide (possible s))

theorem mem_states (s : State m) : s ∈ states m ↔ possible s := by
  rcases s with ⟨a,b⟩
  simp [states, mem_cols]

theorem states_nodup (m : Nat) : (states m).Nodup := by
  unfold states List.Nodup
  apply List.Pairwise.filter
  rw [List.pairwise_flatMap]
  constructor
  · intro x _
    rw [List.pairwise_map]
    exact (cols_nodup m).imp (fun h he => h (congrArg Prod.snd he))
  · apply (cols_nodup m).imp
    intro a b hab x hx y hy e
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
    exact hab (congrArg Prod.fst e)

def preds (t : State m) := (states m).filter (fun s => decide (link s t))
def finals (m : Nat) := (states m).filter (fun s => s.2 == 0)

theorem mem_preds (s t : State m) : s ∈ preds t ↔ possible s ∧ link s t := by
  simp [preds, mem_states]

theorem mem_finals (s : State m) : s ∈ finals m ↔ possible s ∧ s.2 = 0 := by
  simp [finals, mem_states]

def paths : Nat → State m → List (Word m)
  | 0, t => if t = (0,0) then [[]] else []
  | n+1, t =>
    if possible t then
      ((preds t).flatMap (paths n)).map (t.1 :: ·)
    else []

theorem mem_paths (n : Nat) (t : State m) (w : Word m) :
    w ∈ paths n t ↔ w.length = n ∧ internal w ∧ boundary w = t := by
  induction n generalizing w t with
  | zero =>
    cases w with
    | nil => simp [paths, internal, boundary, eq_comm]
    | cons x r => simp [paths]
  | succ n ih =>
    rw [paths]
    split
    next ht =>
      cases w with
      | nil => simp
      | cons x r =>
        rw [List.mem_map, List.length_cons, Nat.succ.injEq, extend_iff]
        constructor
        · rintro ⟨v, hv, h⟩
          obtain ⟨e,f⟩ := List.cons.inj h
          subst v
          obtain ⟨s,hs,hv⟩ := List.mem_flatMap.mp hv
          obtain ⟨l,i,rfl⟩ := (ih s r).mp hv
          exact ⟨l,e.symm,i,((mem_preds _ _).mp hs).2⟩
        · rintro ⟨l,e,i,h⟩
          exact ⟨r, List.mem_flatMap.mpr ⟨boundary r,
            (mem_preds _ _).mpr ⟨boundary_possible r,h⟩,
            (ih _ _).mpr ⟨l,i,rfl⟩⟩, by rw [e]⟩
    next ht =>
      constructor
      · simp
      · rintro ⟨_,_,rfl⟩
        exact False.elim (ht (boundary_possible w))

theorem joined_nodup (n : Nat) (ss : List (State m)) (hs : ss.Nodup)
    (h : ∀ t : State m, (paths n t).Nodup) :
    (ss.flatMap (paths n)).Nodup := by
  rw [List.Nodup, List.pairwise_flatMap]
  refine ⟨fun t _ => h t, ?_⟩
  apply hs.imp
  intro s t hst x hx y hy e
  subst y
  exact hst (((mem_paths _ _ _).mp hx).2.2.symm.trans
    ((mem_paths _ _ _).mp hy).2.2)

theorem paths_nodup (n : Nat) (t : State m) : (paths n t).Nodup := by
  induction n generalizing t with
  | zero => rw [paths]; split <;> simp
  | succ n ih =>
    rw [paths]
    split
    · rw [List.Nodup, List.pairwise_map]
      apply (joined_nodup n (preds t) ((states_nodup m).filter _) ih).imp
      exact fun h e => h (List.cons.inj e).2
    · simp

def complete (m n : Nat) := (finals m).flatMap (paths n)

theorem complete_nodup (m n : Nat) : (complete m n).Nodup :=
  joined_nodup n (finals m) ((states_nodup m).filter _) (paths_nodup n)

theorem mem_complete (n : Nat) (w : Word m) :
    w ∈ complete m n ↔ w.length = n ∧ dominates w := by
  rw [complete, List.mem_flatMap, dominates_iff]
  constructor
  · rintro ⟨s,hs,h⟩
    obtain ⟨l,i,rfl⟩ := (mem_paths n s w).mp h
    exact ⟨l,i,((mem_finals _).mp hs).2⟩
  · rintro ⟨l,i,h⟩
    exact ⟨boundary w,(mem_finals _).mpr ⟨boundary_possible w,h⟩,
      (mem_paths _ _ _).mpr ⟨l,i,rfl⟩⟩

end Grid
