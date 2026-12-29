module

public import Narayana.WordChunks
import Narayana.Words.R012

@[expose] public section

/-! Kernel evaluation for m = 13, 1 ≤ b ≤ a ≤ 63. -/
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 200000

namespace Narayana.Word

private theorem h48 : slab 13 1 48 = true := by decide +kernel

private theorem h56 : slab 13 1 56 = true :=
  slab_join (r := 48) (s := 8) h48 (by decide +kernel)

private theorem h61 : slab 13 1 61 = true :=
  slab_join (r := 56) (s := 5) h56 (by decide +kernel)

private theorem h63 : slab 13 1 63 = true :=
  slab_join (r := 61) (s := 2) h61 (by decide +kernel)

theorem checked13 : series 13 1 = true := series_one h63

end Narayana.Word
