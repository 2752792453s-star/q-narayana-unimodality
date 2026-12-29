module

public import Narayana.WordChunks
import Narayana.Words.R040

@[expose] public section

/-! Kernel evaluation for m = 41, 1 ≤ b ≤ a ≤ 63. -/
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 200000

namespace Narayana.Word

private theorem h34 : slab 41 1 34 = true := by decide +kernel

private theorem h44 : slab 41 1 44 = true :=
  slab_join (r := 34) (s := 10) h34 (by decide +kernel)

private theorem h50 : slab 41 1 50 = true :=
  slab_join (r := 44) (s := 6) h44 (by decide +kernel)

private theorem h54 : slab 41 1 54 = true :=
  slab_join (r := 50) (s := 4) h50 (by decide +kernel)

private theorem h57 : slab 41 1 57 = true :=
  slab_join (r := 54) (s := 3) h54 (by decide +kernel)

private theorem h60 : slab 41 1 60 = true :=
  slab_join (r := 57) (s := 3) h57 (by decide +kernel)

private theorem h63 : slab 41 1 63 = true :=
  slab_join (r := 60) (s := 3) h60 (by decide +kernel)

theorem checked41 : series 41 1 = true := series_one h63

end Narayana.Word
