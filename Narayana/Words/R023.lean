module

public import Narayana.WordChunks
import Narayana.Words.R022

@[expose] public section

/-! Kernel evaluation for m = 23, 1 ≤ b ≤ a ≤ 63. -/
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 200000

namespace Narayana.Word

private theorem h44 : slab 23 1 44 = true := by decide +kernel

private theorem h53 : slab 23 1 53 = true :=
  slab_join (r := 44) (s := 9) h44 (by decide +kernel)

private theorem h58 : slab 23 1 58 = true :=
  slab_join (r := 53) (s := 5) h53 (by decide +kernel)

private theorem h62 : slab 23 1 62 = true :=
  slab_join (r := 58) (s := 4) h58 (by decide +kernel)

private theorem h63 : slab 23 1 63 = true :=
  slab_join (r := 62) (s := 1) h62 (by decide +kernel)

theorem checked23 : series 23 1 = true := series_one h63

end Narayana.Word
