import Reflection
import Numbers6

namespace Grid.Energy.M6
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem mass_good : massOK 6 pops = true := by decide +kernel

theorem start : Bound 14 20 0 P0 :=
  init _ _ _ (by decide +kernel) (by decide +kernel)

theorem step01 : Step 14 20 P0 P1 :=
  step_of_checks mass_good rows01 (by decide +kernel)

theorem step12 : Step 14 20 P1 P2 :=
  step_of_checks mass_good rows12 (by decide +kernel)

theorem step22 : Step 14 20 P2 P2 :=
  step_of_checks mass_good rows22 (by decide +kernel)

theorem bound1 : Bound 14 20 1 P1 :=
  forward start step01

theorem bound2 : Bound 14 20 2 P2 :=
  forward bound1 step12

theorem tailEnd : End 40 2 P2 :=
  end_of_check (by decide +kernel)

theorem limit (k : Nat) (hk : 1 ≤ k) :
    Limit 6 (7*k+1) (10*k+2) 2 :=
  obtain_limit (sustain bound2 step22 _ (by omega)) tailEnd (by decide) (by omega)

#print axioms limit

end Grid.Energy.M6
