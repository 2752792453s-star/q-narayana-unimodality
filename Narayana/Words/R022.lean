module

public import Narayana.WordChunks
import Narayana.Words.R021

@[expose] public section

/-! Kernel evaluation for m = 22, 1 ≤ b ≤ a ≤ 63. -/
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 200000

namespace Narayana.Word

private theorem h45 : slab 22 1 45 = true := by decide +kernel

private theorem h54 : slab 22 1 54 = true :=
  slab_join (r := 45) (s := 9) h45 (by decide +kernel)

private theorem h59 : slab 22 1 59 = true :=
  slab_join (r := 54) (s := 5) h54 (by decide +kernel)

private theorem h63 : slab 22 1 63 = true :=
  slab_join (r := 59) (s := 4) h59 (by decide +kernel)

theorem checked22 : series 22 1 = true := series_one h63

end Narayana.Word
