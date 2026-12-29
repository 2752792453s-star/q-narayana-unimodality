module

public import Narayana.WordChunks
import Narayana.Words.R018

@[expose] public section

/-! Kernel evaluation for m = 19, 1 ≤ b ≤ a ≤ 63. -/
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 200000

namespace Narayana.Word

private theorem h46 : slab 19 1 46 = true := by decide +kernel

private theorem h54 : slab 19 1 54 = true :=
  slab_join (r := 46) (s := 8) h46 (by decide +kernel)

private theorem h59 : slab 19 1 59 = true :=
  slab_join (r := 54) (s := 5) h54 (by decide +kernel)

private theorem h63 : slab 19 1 63 = true :=
  slab_join (r := 59) (s := 4) h59 (by decide +kernel)

theorem checked19 : series 19 1 = true := series_one h63

end Narayana.Word
