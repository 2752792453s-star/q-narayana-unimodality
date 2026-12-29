module

public import Narayana.WordChunks
import Narayana.Words.R045

@[expose] public section

/-! Kernel evaluation for m = 46, 1 ≤ b ≤ a ≤ 63. -/
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 200000

namespace Narayana.Word

private theorem h30 : slab 46 1 30 = true := by decide +kernel

private theorem h40 : slab 46 1 40 = true :=
  slab_join (r := 30) (s := 10) h30 (by decide +kernel)

private theorem h46 : slab 46 1 46 = true :=
  slab_join (r := 40) (s := 6) h40 (by decide +kernel)

private theorem h51 : slab 46 1 51 = true :=
  slab_join (r := 46) (s := 5) h46 (by decide +kernel)

private theorem h55 : slab 46 1 55 = true :=
  slab_join (r := 51) (s := 4) h51 (by decide +kernel)

private theorem h58 : slab 46 1 58 = true :=
  slab_join (r := 55) (s := 3) h55 (by decide +kernel)

private theorem h60 : slab 46 1 60 = true :=
  slab_join (r := 58) (s := 2) h58 (by decide +kernel)

private theorem h62 : slab 46 1 62 = true :=
  slab_join (r := 60) (s := 2) h60 (by decide +kernel)

private theorem h63 : slab 46 1 63 = true :=
  slab_join (r := 62) (s := 1) h62 (by decide +kernel)

theorem checked46 : series 46 1 = true := series_one h63

end Narayana.Word
