module

public import Narayana.WordChunks
import Narayana.Words.R037

@[expose] public section

/-! Kernel evaluation for m = 38, 1 ≤ b ≤ a ≤ 63. -/
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 200000

namespace Narayana.Word

private theorem h36 : slab 38 1 36 = true := by decide +kernel

private theorem h46 : slab 38 1 46 = true :=
  slab_join (r := 36) (s := 10) h36 (by decide +kernel)

private theorem h52 : slab 38 1 52 = true :=
  slab_join (r := 46) (s := 6) h46 (by decide +kernel)

private theorem h56 : slab 38 1 56 = true :=
  slab_join (r := 52) (s := 4) h52 (by decide +kernel)

private theorem h59 : slab 38 1 59 = true :=
  slab_join (r := 56) (s := 3) h56 (by decide +kernel)

private theorem h62 : slab 38 1 62 = true :=
  slab_join (r := 59) (s := 3) h59 (by decide +kernel)

private theorem h63 : slab 38 1 63 = true :=
  slab_join (r := 62) (s := 1) h62 (by decide +kernel)

theorem checked38 : series 38 1 = true := series_one h63

end Narayana.Word
