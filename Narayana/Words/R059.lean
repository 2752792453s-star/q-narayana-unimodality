module

public import Narayana.WordChunks
import Narayana.Words.R058

@[expose] public section

/-! Kernel evaluation for m = 59, 1 ≤ b ≤ a ≤ 63. -/
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 200000

namespace Narayana.Word

private theorem h22 : slab 59 1 22 = true := by decide +kernel

private theorem h31 : slab 59 1 31 = true :=
  slab_join (r := 22) (s := 9) h22 (by decide +kernel)

private theorem h37 : slab 59 1 37 = true :=
  slab_join (r := 31) (s := 6) h31 (by decide +kernel)

private theorem h42 : slab 59 1 42 = true :=
  slab_join (r := 37) (s := 5) h37 (by decide +kernel)

private theorem h46 : slab 59 1 46 = true :=
  slab_join (r := 42) (s := 4) h42 (by decide +kernel)

private theorem h49 : slab 59 1 49 = true :=
  slab_join (r := 46) (s := 3) h46 (by decide +kernel)

private theorem h52 : slab 59 1 52 = true :=
  slab_join (r := 49) (s := 3) h49 (by decide +kernel)

private theorem h54 : slab 59 1 54 = true :=
  slab_join (r := 52) (s := 2) h52 (by decide +kernel)

private theorem h56 : slab 59 1 56 = true :=
  slab_join (r := 54) (s := 2) h54 (by decide +kernel)

private theorem h58 : slab 59 1 58 = true :=
  slab_join (r := 56) (s := 2) h56 (by decide +kernel)

private theorem h60 : slab 59 1 60 = true :=
  slab_join (r := 58) (s := 2) h58 (by decide +kernel)

private theorem h62 : slab 59 1 62 = true :=
  slab_join (r := 60) (s := 2) h60 (by decide +kernel)

private theorem h63 : slab 59 1 63 = true :=
  slab_join (r := 62) (s := 1) h62 (by decide +kernel)

theorem checked59 : series 59 1 = true := series_one h63

end Narayana.Word
