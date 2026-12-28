import Reflection
import Numbers5

namespace Grid.Energy.M5
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem mass_good : massOK 5 pops = true := by decide +kernel

theorem start : Bound 10 12 0 P0 :=
  init _ _ _ (by decide +kernel) (by decide +kernel)

theorem step01 : Step 10 12 P0 P1 :=
  step_of_checks mass_good rows01 (by decide +kernel)

theorem step12 : Step 10 12 P1 P2 :=
  step_of_checks mass_good rows12 (by decide +kernel)

theorem step23 : Step 10 12 P2 P3 :=
  step_of_checks mass_good rows23 (by decide +kernel)

theorem step34 : Step 10 12 P3 P4 :=
  step_of_checks mass_good rows34 (by decide +kernel)

theorem step45 : Step 10 12 P4 P5 :=
  step_of_checks mass_good rows45 (by decide +kernel)

theorem step56 : Step 10 12 P5 P6 :=
  step_of_checks mass_good rows56 (by decide +kernel)

theorem step67 : Step 10 12 P6 P7 :=
  step_of_checks mass_good rows67 (by decide +kernel)

theorem step78 : Step 10 12 P7 P8 :=
  step_of_checks mass_good rows78 (by decide +kernel)

theorem step88 : Step 10 12 P8 P8 :=
  step_of_checks mass_good rows88 (by decide +kernel)

theorem bound1 : Bound 10 12 1 P1 :=
  forward start step01

theorem bound2 : Bound 10 12 2 P2 :=
  forward bound1 step12

theorem bound3 : Bound 10 12 3 P3 :=
  forward bound2 step23

theorem bound4 : Bound 10 12 4 P4 :=
  forward bound3 step34

theorem bound5 : Bound 10 12 5 P5 :=
  forward bound4 step45

theorem bound6 : Bound 10 12 6 P6 :=
  forward bound5 step56

theorem bound7 : Bound 10 12 7 P7 :=
  forward bound6 step67

theorem bound8 : Bound 10 12 8 P8 :=
  forward bound7 step78

theorem tailEnd : End 40 8 P8 :=
  end_of_check (by decide +kernel)

theorem smallEnd : End 40 13 P6 :=
  end_of_check (by decide +kernel)

theorem limit (k : Nat) (hk : 1 ≤ k) :
    Limit 5 (5*k+1) (6*k+2) (if k = 1 then 13 else 8) := by
  by_cases e : k = 1
  · subst k; exact obtain_limit bound6 smallEnd (by decide) (by decide)
  · rw [if_neg e]
    exact obtain_limit (sustain bound8 step88 _ (by omega)) tailEnd (by decide) (by omega)

#print axioms limit

end Grid.Energy.M5
