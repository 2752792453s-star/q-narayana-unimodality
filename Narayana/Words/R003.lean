module

public import Narayana.WordChunks
import Narayana.Words.R002

@[expose] public section

/-! Kernel evaluation for m = 3, 1 ≤ b ≤ a ≤ 63. -/
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 200000

namespace Narayana.Word

private theorem h49 : slab 3 1 49 = true := by decide +kernel

private theorem h57 : slab 3 1 57 = true :=
  slab_join (r := 49) (s := 8) h49 (by decide +kernel)

private theorem h62 : slab 3 1 62 = true :=
  slab_join (r := 57) (s := 5) h57 (by decide +kernel)

private theorem h63 : slab 3 1 63 = true :=
  slab_join (r := 62) (s := 1) h62 (by decide +kernel)

theorem checked3 : series 3 1 = true := series_one h63

end Narayana.Word
