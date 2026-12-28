import Staircase.Coordinates
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! Original graph H(q), and its faithful encoding by a profile and four partitions. -/
namespace Staircase
open YoungDiagram
noncomputable section

/-- The vertex set X_q of equation (2) on page 2. -/
def V (q : ℕ) := {p : Twin // wt p = q ∧ d p.1 + d p.2 = rho q}

instance (q : ℕ) : Finite (V q) := by
  let s : Set Twin := {p | wt p = q ∧ d p.1 + d p.2 = rho q}
  have hs : s.Finite := by
    apply ((finite_shapes q).prod (finite_shapes q)).subset
    intro p hp
    have e : p.1.card + p.2.card = q := hp.1
    exact ⟨show p.1.card ≤ q by omega,show p.2.card ≤ q by omega⟩
  exact Set.finite_coe_iff.mpr hs

def diff (x y : Twin) := D x.1 y.1 + D x.2 y.2

lemma diff_iff {q : ℕ} (x y : V q) : diff x.val y.val = 2 ↔ wt (x.val ⊔ y.val) = q+1 := by
  have hx := x.property.1
  have hy := y.property.1
  have h₁ := D_balance x.val.1 y.val.1
  have h₂ := D_balance x.val.2 y.val.2
  unfold diff wt at *
  rw [Prod.fst_sup,Prod.snd_sup]
  omega

/-- Undirected simple graph with the literal two-cell test. -/
def H (q : ℕ) : SimpleGraph (V q) where
  Adj x y := diff x.val y.val = 2
  symm := by
    intro x y h
    exact (diff_iff y x).mpr ((sup_comm y.val x.val) ▸ (diff_iff x y).mp h)
  loopless := by
    intro x h
    have he := (diff_iff x x).mp h
    rw [sup_idem,x.property.1] at he
    omega

/-- Cardinality of the set of unordered edges. -/
def edges (q : ℕ) := Nat.card (H q).edgeSet

/-- Profile, four partitions and their exact weight constraint. -/
@[ext] structure Label (q : ℕ) where
  a : ℕ
  b : ℕ
  L : Twin
  R : Twin
  prof : a+b = rho q
  area : T a + T b + (wt L + wt R) = q

variable {q : ℕ}
namespace Label

lemma bounds (x : Label q) :
    wt x.L + wt x.R ≤ x.a ∧ wt x.L + wt x.R ≤ x.b :=
  slack_le x.prof x.area

lemma hL (x : Label q) : ht x.L ≤ x.a := by
  have := ht_le x.L; have := x.bounds; omega
lemma hR (x : Label q) : ht x.R ≤ x.b := by
  have := ht_le x.R; have := x.bounds; omega

def draw (x : Label q) : Twin := (build x.a x.L, build x.b x.R)

@[simp] lemma rankL (x : Label q) : d x.draw.1 = x.a := d_build x.hL
@[simp] lemma rankR (x : Label q) : d x.draw.2 = x.b := d_build x.hR
lemma sizeL (x : Label q) : x.draw.1.card = T x.a + wt x.L :=
  card_build (Nat.le_succ_of_le x.hL)
lemma sizeR (x : Label q) : x.draw.2.card = T x.b + wt x.R :=
  card_build (Nat.le_succ_of_le x.hR)

@[simp] lemma draw_wt (x : Label q) : wt x.draw = q := by
  unfold wt
  rw [x.sizeL,x.sizeR]
  have := x.area
  omega

def vertex (x : Label q) : V q := ⟨x.draw,x.draw_wt,by rw [rankL,rankR,x.prof]⟩

lemma draw_injective : Function.Injective (draw (q:=q)) := by
  intro x y he
  have ha : x.a=y.a := by rw [← x.rankL,← y.rankL,he]
  have hb : x.b=y.b := by rw [← x.rankR,← y.rankR,he]
  have hl : x.draw.1 = build x.a y.L := by rw [ha,he]; rfl
  have hr : x.draw.2 = build x.b y.R := by rw [hb,he]; rfl
  have bl := x.bounds
  apply Label.ext ha hb
  · refine build_rigid (r:=x.a) ?_ hl
    change x.draw.1.card < _
    rw [x.sizeL,T_succ]; omega
  · refine build_rigid (r:=x.b) ?_ hr
    change x.draw.2.card < _
    rw [x.sizeR,T_succ]; omega

lemma vertex_injective : Function.Injective (vertex (q:=q)) := by
  intro x y h
  exact draw_injective (congrArg Subtype.val h)

lemma vertex_surjective : Function.Surjective (vertex (q:=q)) := by
  rintro ⟨⟨U,V'⟩,h,p⟩
  change U.card + V'.card = q at h
  change d U + d V' = rho q at p
  have l := too_many (q:=q) (a:=d U+1) (b:=d V') (by omega)
  have r := too_many (q:=q) (a:=d U) (b:=d V'+1) (by omega)
  have := cost_le U
  have := cost_le V'
  obtain ⟨L,⟨hL,hLe⟩,_⟩ := staircase_coordinates (X:=U) rfl (by omega)
  obtain ⟨R,⟨hR,hRe⟩,_⟩ := staircase_coordinates (X:=V') rfl (by omega)
  refine ⟨⟨d U,d V',L,R,p,by omega⟩,Subtype.ext ?_⟩
  exact Prod.ext hLe hRe

def equiv (q : ℕ) : Label q ≃ V q :=
  Equiv.ofBijective vertex ⟨vertex_injective,vertex_surjective⟩

instance instFinite (q : ℕ) : Finite (Label q) :=
  Finite.of_injective vertex vertex_injective

/-- Shift both staircases, keeping the four extension diagrams unchanged. -/
def up (x : Label q) : Label (next q) where
  a := x.a + 1
  b := x.b + 1
  L := x.L
  R := x.R
  prof := by rw [rho_next]; have := x.prof; omega
  area := by rw [T_succ,T_succ]; unfold next; have := x.area; have := x.prof; omega

lemma up_injective : Function.Injective (up (q:=q)) := by
  intro x y h
  exact Label.ext (Nat.succ.inj (congrArg Label.a h)) (Nat.succ.inj (congrArg Label.b h))
    (congrArg (@Label.L (next q)) h) (congrArg (@Label.R (next q)) h)

lemma up_surjective : Function.Surjective (up (q:=q)) := by
  rintro ⟨a,b,L,R,p,e⟩
  have g := shifted_positive p (show T a+T b ≤ next q by omega)
  rw [rho_next] at p
  unfold next at e
  cases a with
  | zero => omega
  | succ a =>
    cases b with
    | zero => omega
    | succ b =>
      rw [T_succ,T_succ] at e
      exact ⟨⟨a,b,L,R,by omega,by omega⟩,rfl⟩

def step (q : ℕ) : Label q ≃ Label (next q) :=
  Equiv.ofBijective up ⟨up_injective,up_surjective⟩

end Label
end
end Staircase
