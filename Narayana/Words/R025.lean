module

public import Narayana.WordChunks
import Narayana.Words.R024

@[expose] public section

/-! Kernel evaluation for m = 25, 1 ≤ b ≤ a ≤ 63. -/
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 200000

namespace Narayana.Word

private theorem h43 : slab 25 1 43 = true := by decide +kernel

private theorem h52 : slab 25 1 52 = true :=
  slab_join (r := 43) (s := 9) h43 (by decide +kernel)

private theorem h57 : slab 25 1 57 = true :=
  slab_join (r := 52) (s := 5) h52 (by decide +kernel)

private theorem h61 : slab 25 1 61 = true :=
  slab_join (r := 57) (s := 4) h57 (by decide +kernel)

private theorem h63 : slab 25 1 63 = true :=
  slab_join (r := 61) (s := 2) h61 (by decide +kernel)

theorem checked25 : series 25 1 = true := series_one h63

end Narayana.Word
