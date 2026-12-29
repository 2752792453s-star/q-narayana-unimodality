module

public import Narayana.WordChunks
import Narayana.Words.R033

@[expose] public section

/-! Kernel evaluation for m = 34, 1 ≤ b ≤ a ≤ 63. -/
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 200000

namespace Narayana.Word

private theorem h38 : slab 34 1 38 = true := by decide +kernel

private theorem h48 : slab 34 1 48 = true :=
  slab_join (r := 38) (s := 10) h38 (by decide +kernel)

private theorem h54 : slab 34 1 54 = true :=
  slab_join (r := 48) (s := 6) h48 (by decide +kernel)

private theorem h58 : slab 34 1 58 = true :=
  slab_join (r := 54) (s := 4) h54 (by decide +kernel)

private theorem h61 : slab 34 1 61 = true :=
  slab_join (r := 58) (s := 3) h58 (by decide +kernel)

private theorem h63 : slab 34 1 63 = true :=
  slab_join (r := 61) (s := 2) h61 (by decide +kernel)

theorem checked34 : series 34 1 = true := series_one h63

end Narayana.Word
