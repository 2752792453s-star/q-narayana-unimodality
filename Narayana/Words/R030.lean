module

public import Narayana.WordChunks
import Narayana.Words.R029

@[expose] public section

/-! Kernel evaluation for m = 30, 1 ≤ b ≤ a ≤ 63. -/
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 200000

namespace Narayana.Word

private theorem h41 : slab 30 1 41 = true := by decide +kernel

private theorem h50 : slab 30 1 50 = true :=
  slab_join (r := 41) (s := 9) h41 (by decide +kernel)

private theorem h56 : slab 30 1 56 = true :=
  slab_join (r := 50) (s := 6) h50 (by decide +kernel)

private theorem h60 : slab 30 1 60 = true :=
  slab_join (r := 56) (s := 4) h56 (by decide +kernel)

private theorem h63 : slab 30 1 63 = true :=
  slab_join (r := 60) (s := 3) h60 (by decide +kernel)

theorem checked30 : series 30 1 = true := series_one h63

end Narayana.Word
