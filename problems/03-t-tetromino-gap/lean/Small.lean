import Checkpoints
namespace Strip
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem small5 : wide5.stream 24 = wide5.stream 19 ∧ (wide5.stream 24).ok=true := by
  decide +kernel
theorem small7 : wide7.stream 32 = wide7.stream 25 ∧ (wide7.stream 32).ok=true := by
  decide +kernel
theorem small9 : wide9.stream 51 = wide9.stream 34 ∧ (wide9.stream 51).ok=true := by
  decide +kernel

theorem exact5 : ∀ n, Exact 5 n (wide5.gap n) :=
  Rule.certify v5 (l:=19) (by decide) small5.1 small5.2
theorem exact7 : ∀ n, Exact 7 n (wide7.gap n) :=
  Rule.certify v7 (l:=25) (by decide) small7.1 small7.2
theorem exact9 : ∀ n, Exact 9 n (wide9.gap n) :=
  Rule.certify v9 (l:=34) (by decide) small9.1 small9.2

#print axioms exact5
#print axioms exact7
#print axioms exact9
end Strip
