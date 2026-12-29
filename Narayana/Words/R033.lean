module

public import Narayana.WordChunks
import Narayana.Words.R032

@[expose] public section

/-! Kernel evaluation for m = 33, 1 ≤ b ≤ a ≤ 63. -/
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 200000

namespace Narayana.Word

private theorem h39 : slab 33 1 39 = true := by decide +kernel

private theorem h48 : slab 33 1 48 = true :=
  slab_join (r := 39) (s := 9) h39 (by decide +kernel)

private theorem h54 : slab 33 1 54 = true :=
  slab_join (r := 48) (s := 6) h48 (by decide +kernel)

private theorem h58 : slab 33 1 58 = true :=
  slab_join (r := 54) (s := 4) h54 (by decide +kernel)

private theorem h61 : slab 33 1 61 = true :=
  slab_join (r := 58) (s := 3) h58 (by decide +kernel)

private theorem h63 : slab 33 1 63 = true :=
  slab_join (r := 61) (s := 2) h61 (by decide +kernel)

theorem checked33 : series 33 1 = true := series_one h63

end Narayana.Word
