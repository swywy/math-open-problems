import Xu

/-!
# Independent spelling of the target

This file gives a second, self-contained *statement* (not a second proof).
Its type contains no Xu definitions: an Equiv to the closed interval, and
the natural absolute value of an integer subtraction on each unordered edge.
-/
namespace Literal
open scoped Classical
open SimpleGraph
variable {V : Type*} [Fintype V]

theorem question (G : SimpleGraph V) (ht : G.IsTree) :
    ∃ σ : V ≃ Set.Icc 1 (Fintype.card V),
      (∑ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun u v : V => Int.natAbs ((↑(σ u).val : ℤ) - (↑(σ v).val : ℤ)),
          by intro a b; dsimp; omega⟩ e) =
      Fintype.card V * (Fintype.card V - 1) / 2 := by
  obtain ⟨f,hf,score⟩ := Xu.sum_existence G ht
  let g : V → Set.Icc 1 (Fintype.card V) := fun v => ⟨f v,hf.mapsTo (Set.mem_univ _)⟩
  have hg : Function.Bijective g := by
    constructor
    · intro i j h
      exact hf.injOn (Set.mem_univ _) (Set.mem_univ _) (congrArg Subtype.val h)
    · intro b
      obtain ⟨i,_,hi⟩ := hf.surjOn b.property
      exact ⟨i,Subtype.ext hi⟩
  refine ⟨Equiv.ofBijective g hg,?_⟩
  rw [← score]
  apply Finset.sum_congr rfl
  intro e _
  induction e using Sym2.inductionOn with
  | _ i j =>
    change Int.natAbs ((f i : ℤ) - (f j : ℤ)) = Nat.dist (f i) (f j)
    unfold Nat.dist
    omega

end Literal
