module

public import Narayana.WordChunks
import Narayana.Words.R031

@[expose] public section

/-! Kernel evaluation for m = 32, 1 ≤ b ≤ a ≤ 63. -/
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 200000

namespace Narayana.Word

private theorem h40 : slab 32 1 40 = true := by decide +kernel

private theorem h49 : slab 32 1 49 = true :=
  slab_join (r := 40) (s := 9) h40 (by decide +kernel)

private theorem h55 : slab 32 1 55 = true :=
  slab_join (r := 49) (s := 6) h49 (by decide +kernel)

private theorem h59 : slab 32 1 59 = true :=
  slab_join (r := 55) (s := 4) h55 (by decide +kernel)

private theorem h62 : slab 32 1 62 = true :=
  slab_join (r := 59) (s := 3) h59 (by decide +kernel)

private theorem h63 : slab 32 1 63 = true :=
  slab_join (r := 62) (s := 1) h62 (by decide +kernel)

theorem checked32 : series 32 1 = true := series_one h63

end Narayana.Word
