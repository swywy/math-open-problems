import Staircase.Deletions

/-! A block has one clique on m+n+2 vertices. To count the extra ordered
edges, remove the diagonal and both orientations of the two paths. -/
namespace Staircase
noncomputable section
variable {α : Type} {q m n : ℕ}

def forward (f : Fin (m+1) → α) (i : Fin m) := (f i.castSucc, f i.succ)
def backward (f : Fin (m+1) → α) (i : Fin m) := (f i.succ, f i.castSucc)
def path (f : Fin (m+1) → α) := Set.range (forward f) ∪ Set.range (backward f)

lemma path_card {f : Fin (m+1) → α} (hf : Function.Injective f) :
    (path f).ncard = 2*m := by
  have hf₁ : Function.Injective (forward f) := by
    intro i j e
    exact Fin.castSucc_injective _ (hf (congrArg Prod.fst e))
  have hf₂ : Function.Injective (backward f) := by
    intro i j e
    exact Fin.castSucc_injective _ (hf (congrArg Prod.snd e))
  have dj : Disjoint (Set.range (forward f)) (Set.range (backward f)) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨i,rfl⟩ ⟨j,e⟩
    have a : j.succ = i.castSucc := hf (congrArg Prod.fst e)
    have b : j.castSucc = i.succ := hf (congrArg Prod.snd e)
    have h₁ : j.val + 1 = i.val := congrArg Fin.val a
    have h₂ : j.val = i.val + 1 := congrArg Fin.val b
    omega
  rw [path,Set.ncard_union_eq dj (Set.finite_range _) (Set.finite_range _),
    Set.ncard_range_of_injective hf₁,Set.ncard_range_of_injective hf₂,Nat.card_fin]
  omega

lemma path_elim {f : Fin (m+1) → α} {x y : α} (h : (x,y) ∈ path f) :
    ∃ i j, x=f i ∧ y=f j ∧ (i.val+1=j.val ∨ j.val+1=i.val) := by
  rcases h with ⟨i,e⟩ | ⟨i,e⟩
  · exact ⟨i.castSucc,i.succ,congrArg Prod.fst e.symm,congrArg Prod.snd e.symm,Or.inl rfl⟩
  · exact ⟨i.succ,i.castSucc,congrArg Prod.fst e.symm,congrArg Prod.snd e.symm,Or.inr rfl⟩

lemma path_intro {f : Fin (m+1) → α} {i j : Fin (m+1)}
    (h : i.val+1=j.val ∨ j.val+1=i.val) : (f i,f j) ∈ path f := by
  rcases h with a|b
  · let k : Fin m := ⟨i.val,by omega⟩
    have hk : k.succ=j := Fin.ext a
    exact Or.inl ⟨k,Prod.ext rfl (congrArg f hk)⟩
  · let k : Fin m := ⟨j.val,by omega⟩
    have hk : k.succ=i := Fin.ext b
    exact Or.inr ⟨k,Prod.ext (congrArg f hk) rfl⟩

namespace Upper

/-- All labels drawing subdiagrams of the upper pair. -/
def group (q m n : ℕ) := {x : Label q | x.draw ≤ stairs (m+1) (n+1)}
def diag (q m n : ℕ) := (fun x => (x,x)) '' group q m n
def clique (q m n : ℕ) :=
  {p : Label q × Label q | p.1.draw ⊔ p.2.draw = stairs (m+1) (n+1)}
def paths (t : Top q (m+1) (n+1)) := path (left t) ∪ path (right t)

variable (t : Top q (m+1) (n+1))

lemma group_eq : group q m n = Set.range (left t) ∪ Set.range (right t) := by
  ext x
  constructor
  · exact exhaustive t
  · rintro (⟨i,rfl⟩|⟨j,rfl⟩)
    · exact left_le t i
    · exact right_le t j

include t in
lemma group_card : (group q m n).ncard = m+n+2 := by
  have dj : Disjoint (Set.range (left t)) (Set.range (right t)) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨i,rfl⟩ ⟨j,e⟩
    exact different t i j e.symm
  rw [group_eq t,Set.ncard_union_eq dj,Set.ncard_range_of_injective (left_inj t),
    Set.ncard_range_of_injective (right_inj t),Nat.card_fin,Nat.card_fin]
  omega

include t in
lemma clique_card :
    (clique q m n).ncard + (m+n+2) = (m+n+2)*(m+n+2) := by
  have e : clique q m n ∪ diag q m n = group q m n ×ˢ group q m n := by
    ext ⟨x,y⟩
    constructor
    · rintro (he|⟨z,hz,he⟩)
      · change x.draw ⊔ y.draw = stairs (m+1) (n+1) at he
        exact ⟨le_trans le_sup_left he.le,le_trans le_sup_right he.le⟩
      · change (z,z) = (x,y) at he
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
        exact ⟨hz,hz⟩
    · rintro ⟨hx,hy⟩
      by_cases hxy : x=y
      · subst y; exact Or.inr ⟨x,hx,rfl⟩
      · exact Or.inl ((join_iff t hx hy).mpr hxy)
  have dj : Disjoint (clique q m n) (diag q m n) := by
    apply Set.disjoint_left.mpr
    rintro _ he ⟨x,hx,rfl⟩
    exact ((join_iff t hx hx).mp he) rfl
  have inj : Function.Injective (fun x : Label q => (x,x)) := fun _ _ h => congrArg Prod.fst h
  have eq := congrArg Set.ncard e
  rw [Set.ncard_union_eq dj,diag,Set.ncard_image_of_injective _ inj,Set.ncard_prod,
      group_card t] at eq
  exact eq

lemma paths_card : (paths t).ncard = 2*m+2*n := by
  have dj : Disjoint (path (left t)) (path (right t)) := by
    apply Set.disjoint_left.mpr
    rintro ⟨x,y⟩ hx hy
    obtain ⟨i,_,h₁,_⟩ := path_elim hx
    obtain ⟨j,_,h₂,_⟩ := path_elim hy
    exact different t i j (h₁.symm.trans h₂)
  rw [paths,Set.ncard_union_eq dj,path_card (left_inj t),path_card (right_inj t)]

lemma paths_iff (x y : Label q) :
    (x,y) ∈ paths t ↔ (x,y) ∈ clique q m n ∧ x.Ref y := by
  constructor
  · rintro (h|h)
    · obtain ⟨i,j,rfl,rfl,hij⟩ := path_elim h
      have hr := (ref_left t i j).mpr hij
      exact ⟨(join_iff t (left_le t i) (left_le t j)).mpr
        (fun he => (show i≠j by omega) (left_inj t he)),hr⟩
    · obtain ⟨i,j,rfl,rfl,hij⟩ := path_elim h
      have hr := (ref_right t i j).mpr hij
      exact ⟨(join_iff t (right_le t i) (right_le t j)).mpr
        (fun he => (show i≠j by omega) (right_inj t he)),hr⟩
  · rintro ⟨he,hr⟩
    change x.draw ⊔ y.draw = stairs (m+1) (n+1) at he
    have hx := exhaustive t (x:=x) (le_trans le_sup_left he.le)
    have hy := exhaustive t (x:=y) (le_trans le_sup_right he.le)
    rcases hx with ⟨i,rfl⟩|⟨i,rfl⟩ <;> rcases hy with ⟨j,rfl⟩|⟨j,rfl⟩
    · exact Or.inl (path_intro ((ref_left t i j).mp hr))
    · exact ((no_cross_ref t i j).1 hr).elim
    · exact ((no_cross_ref t j i).2 hr).elim
    · exact Or.inr (path_intro ((ref_right t i j).mp hr))

include t in
theorem block_card :
    (block q (m+1) (n+1)).ncard + (2*m+2*n) + (m+n+2) = (m+n+2)*(m+n+2) := by
  have sub : paths t ⊆ clique q m n := by
    rintro ⟨x,y⟩ h; exact ((paths_iff t x y).mp h).1
  have e : block q (m+1) (n+1) = clique q m n \ paths t := by
    ext ⟨x,y⟩
    rw [Set.mem_diff,paths_iff]
    change ((x,y) ∈ clique q m n ∧ ¬x.Ref y) ↔ _
    tauto
  rw [e,← paths_card t,Set.ncard_diff_add_ncard_of_subset sub]
  exact clique_card t

end Upper
end
end Staircase
