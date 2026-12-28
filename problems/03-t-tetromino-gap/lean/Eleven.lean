import Hints
namespace Strip
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
/- Each stage has a normal frontier, no exceptional trit at a column
   boundary, and all checks successful. No checkpoint is assumed. -/
def cp0 := wide11.stream 0
theorem eq0 : wide11.stream 0 = cp0 := rfl

def cp5 : Rule.Log := ⟨⟨frontier11% 5,0⟩,true⟩
theorem part5 : wide11.block 0 cp0 5=cp5 := by decide +kernel
theorem eq5 : wide11.stream 5=cp5 :=
  wide11.through 0 5 cp0 cp5 eq0 part5

def cp10 : Rule.Log := ⟨⟨frontier11% 10,0⟩,true⟩
theorem part10 : wide11.block 5 cp5 5=cp10 := by decide +kernel
theorem eq10 : wide11.stream 10=cp10 :=
  wide11.through 5 5 cp5 cp10 eq5 part10

def cp15 : Rule.Log := ⟨⟨frontier11% 15,0⟩,true⟩
theorem part15 : wide11.block 10 cp10 5=cp15 := by decide +kernel
theorem eq15 : wide11.stream 15=cp15 :=
  wide11.through 10 5 cp10 cp15 eq10 part15

def cp20 : Rule.Log := ⟨⟨frontier11% 20,0⟩,true⟩
theorem part20 : wide11.block 15 cp15 5=cp20 := by decide +kernel
theorem eq20 : wide11.stream 20=cp20 :=
  wide11.through 15 5 cp15 cp20 eq15 part20

def cp25 : Rule.Log := ⟨⟨frontier11% 25,0⟩,true⟩
theorem part25 : wide11.block 20 cp20 5=cp25 := by decide +kernel
theorem eq25 : wide11.stream 25=cp25 :=
  wide11.through 20 5 cp20 cp25 eq20 part25

def cp30 : Rule.Log := ⟨⟨frontier11% 30,0⟩,true⟩
theorem part30 : wide11.block 25 cp25 5=cp30 := by decide +kernel
theorem eq30 : wide11.stream 30=cp30 :=
  wide11.through 25 5 cp25 cp30 eq25 part30

def cp35 : Rule.Log := ⟨⟨frontier11% 35,0⟩,true⟩
theorem part35 : wide11.block 30 cp30 5=cp35 := by decide +kernel
theorem eq35 : wide11.stream 35=cp35 :=
  wide11.through 30 5 cp30 cp35 eq30 part35

def cp40 : Rule.Log := ⟨⟨frontier11% 40,0⟩,true⟩
theorem part40 : wide11.block 35 cp35 5=cp40 := by decide +kernel
theorem eq40 : wide11.stream 40=cp40 :=
  wide11.through 35 5 cp35 cp40 eq35 part40

def cp45 : Rule.Log := ⟨⟨frontier11% 45,0⟩,true⟩
theorem part45 : wide11.block 40 cp40 5=cp45 := by decide +kernel
theorem eq45 : wide11.stream 45=cp45 :=
  wide11.through 40 5 cp40 cp45 eq40 part45

def cp50 : Rule.Log := ⟨⟨frontier11% 50,0⟩,true⟩
theorem part50 : wide11.block 45 cp45 5=cp50 := by decide +kernel
theorem eq50 : wide11.stream 50=cp50 :=
  wide11.through 45 5 cp45 cp50 eq45 part50

def cp52 : Rule.Log := ⟨⟨frontier11% 52,0⟩,true⟩
theorem part52 : wide11.block 50 cp50 2=cp52 := by decide +kernel
theorem eq52 : wide11.stream 52=cp52 :=
  wide11.through 50 2 cp50 cp52 eq50 part52

def cp57 : Rule.Log := ⟨⟨frontier11% 57,0⟩,true⟩
theorem part57 : wide11.block 52 cp52 5=cp57 := by decide +kernel
theorem eq57 : wide11.stream 57=cp57 :=
  wide11.through 52 5 cp52 cp57 eq52 part57

def cp62 : Rule.Log := ⟨⟨frontier11% 62,0⟩,true⟩
theorem part62 : wide11.block 57 cp57 5=cp62 := by decide +kernel
theorem eq62 : wide11.stream 62=cp62 :=
  wide11.through 57 5 cp57 cp62 eq57 part62

def cp67 : Rule.Log := ⟨⟨frontier11% 67,0⟩,true⟩
theorem part67 : wide11.block 62 cp62 5=cp67 := by decide +kernel
theorem eq67 : wide11.stream 67=cp67 :=
  wide11.through 62 5 cp62 cp67 eq62 part67

def cp72 : Rule.Log := ⟨⟨frontier11% 72,0⟩,true⟩
theorem part72 : wide11.block 67 cp67 5=cp72 := by decide +kernel
theorem eq72 : wide11.stream 72=cp72 :=
  wide11.through 67 5 cp67 cp72 eq67 part72

def cp77 : Rule.Log := ⟨⟨frontier11% 77,0⟩,true⟩
theorem part77 : wide11.block 72 cp72 5=cp77 := by decide +kernel
theorem eq77 : wide11.stream 77=cp77 :=
  wide11.through 72 5 cp72 cp77 eq72 part77

def cp82 : Rule.Log := ⟨⟨frontier11% 82,0⟩,true⟩
theorem part82 : wide11.block 77 cp77 5=cp82 := by decide +kernel
theorem eq82 : wide11.stream 82=cp82 :=
  wide11.through 77 5 cp77 cp82 eq77 part82

theorem part87 : wide11.block 82 cp82 5=cp52 := by decide +kernel
theorem eq87 : wide11.stream 87=cp52 :=
  wide11.through 82 5 cp82 cp52 eq82 part87

theorem elevenCycle : wide11.stream 87=wide11.stream 52 ∧
    (wide11.stream 87).ok=true :=
  ⟨eq87.trans eq52.symm, by rw [eq87]; rfl⟩
theorem exact11 : ∀ n, Exact 11 n (wide11.gap n) :=
  Rule.certify v11 (l:=52) (by decide) elevenCycle.1 elevenCycle.2
#print axioms elevenCycle
#print axioms exact11
end Strip
