module

public import Narayana.WordChunks
import Narayana.Words.R039

@[expose] public section

/-! Kernel evaluation for m = 40, 1 ≤ b ≤ a ≤ 63. -/
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 200000

namespace Narayana.Word

private theorem h34 : slab 40 1 34 = true := by decide +kernel

private theorem h44 : slab 40 1 44 = true :=
  slab_join (r := 34) (s := 10) h34 (by decide +kernel)

private theorem h50 : slab 40 1 50 = true :=
  slab_join (r := 44) (s := 6) h44 (by decide +kernel)

private theorem h54 : slab 40 1 54 = true :=
  slab_join (r := 50) (s := 4) h50 (by decide +kernel)

private theorem h58 : slab 40 1 58 = true :=
  slab_join (r := 54) (s := 4) h54 (by decide +kernel)

private theorem h61 : slab 40 1 61 = true :=
  slab_join (r := 58) (s := 3) h58 (by decide +kernel)

private theorem h63 : slab 40 1 63 = true :=
  slab_join (r := 61) (s := 2) h61 (by decide +kernel)

theorem checked40 : series 40 1 = true := series_one h63

end Narayana.Word
