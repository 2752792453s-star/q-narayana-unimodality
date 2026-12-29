module

public import Narayana.WordChunks
import Narayana.Words.R051

@[expose] public section

/-! Kernel evaluation for m = 52, 1 ≤ b ≤ a ≤ 63. -/
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 200000

namespace Narayana.Word

private theorem h26 : slab 52 1 26 = true := by decide +kernel

private theorem h36 : slab 52 1 36 = true :=
  slab_join (r := 26) (s := 10) h26 (by decide +kernel)

private theorem h42 : slab 52 1 42 = true :=
  slab_join (r := 36) (s := 6) h36 (by decide +kernel)

private theorem h47 : slab 52 1 47 = true :=
  slab_join (r := 42) (s := 5) h42 (by decide +kernel)

private theorem h51 : slab 52 1 51 = true :=
  slab_join (r := 47) (s := 4) h47 (by decide +kernel)

private theorem h54 : slab 52 1 54 = true :=
  slab_join (r := 51) (s := 3) h51 (by decide +kernel)

private theorem h57 : slab 52 1 57 = true :=
  slab_join (r := 54) (s := 3) h54 (by decide +kernel)

private theorem h59 : slab 52 1 59 = true :=
  slab_join (r := 57) (s := 2) h57 (by decide +kernel)

private theorem h61 : slab 52 1 61 = true :=
  slab_join (r := 59) (s := 2) h59 (by decide +kernel)

private theorem h63 : slab 52 1 63 = true :=
  slab_join (r := 61) (s := 2) h61 (by decide +kernel)

theorem checked52 : series 52 1 = true := series_one h63

end Narayana.Word
