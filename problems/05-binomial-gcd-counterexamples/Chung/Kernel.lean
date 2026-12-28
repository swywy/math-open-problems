import Chung.Data

/-! Kernel reduction only. No computation via a native compiler. -/
namespace Chung

theorem step_pos : 0 < step := by decide +kernel
theorem expo_ne_nil : expo ≠ [] := by decide +kernel
theorem gap_ok : gap expo = true := by decide +kernel
theorem valid_ok : table.all (valid step expo) = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_ok : (forms expo.length 3).all (covered expo table) = true := by
  decide +kernel

end Chung
