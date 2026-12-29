module

public import Narayana.WordChunks
import Narayana.Words.R038

@[expose] public section

/-! Kernel evaluation for m = 39, 1 ≤ b ≤ a ≤ 63. -/
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 200000

namespace Narayana.Word

private theorem h35 : slab 39 1 35 = true := by decide +kernel

private theorem h45 : slab 39 1 45 = true :=
  slab_join (r := 35) (s := 10) h35 (by decide +kernel)

private theorem h51 : slab 39 1 51 = true :=
  slab_join (r := 45) (s := 6) h45 (by decide +kernel)

private theorem h55 : slab 39 1 55 = true :=
  slab_join (r := 51) (s := 4) h51 (by decide +kernel)

private theorem h58 : slab 39 1 58 = true :=
  slab_join (r := 55) (s := 3) h55 (by decide +kernel)

private theorem h61 : slab 39 1 61 = true :=
  slab_join (r := 58) (s := 3) h58 (by decide +kernel)

private theorem h63 : slab 39 1 63 = true :=
  slab_join (r := 61) (s := 2) h61 (by decide +kernel)

theorem checked39 : series 39 1 = true := series_one h63

end Narayana.Word
