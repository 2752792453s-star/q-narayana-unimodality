module

public import Narayana.WordChunks
import Narayana.Words.R026

@[expose] public section

/-! Kernel evaluation for m = 27, 1 ≤ b ≤ a ≤ 63. -/
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 200000

namespace Narayana.Word

private theorem h42 : slab 27 1 42 = true := by decide +kernel

private theorem h51 : slab 27 1 51 = true :=
  slab_join (r := 42) (s := 9) h42 (by decide +kernel)

private theorem h57 : slab 27 1 57 = true :=
  slab_join (r := 51) (s := 6) h51 (by decide +kernel)

private theorem h61 : slab 27 1 61 = true :=
  slab_join (r := 57) (s := 4) h57 (by decide +kernel)

private theorem h63 : slab 27 1 63 = true :=
  slab_join (r := 61) (s := 2) h61 (by decide +kernel)

theorem checked27 : series 27 1 = true := series_one h63

end Narayana.Word
