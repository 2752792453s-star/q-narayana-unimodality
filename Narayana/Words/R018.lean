module

public import Narayana.WordChunks
import Narayana.Words.R017

@[expose] public section

/-! Kernel evaluation for m = 18, 1 ≤ b ≤ a ≤ 63. -/
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 200000

namespace Narayana.Word

private theorem h46 : slab 18 1 46 = true := by decide +kernel

private theorem h55 : slab 18 1 55 = true :=
  slab_join (r := 46) (s := 9) h46 (by decide +kernel)

private theorem h60 : slab 18 1 60 = true :=
  slab_join (r := 55) (s := 5) h55 (by decide +kernel)

private theorem h63 : slab 18 1 63 = true :=
  slab_join (r := 60) (s := 3) h60 (by decide +kernel)

theorem checked18 : series 18 1 = true := series_one h63

end Narayana.Word
