module

public import Narayana.WordChunks
import Narayana.Words.R046

@[expose] public section

/-! Kernel evaluation for m = 47, 1 ≤ b ≤ a ≤ 63. -/
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 200000

namespace Narayana.Word

private theorem h30 : slab 47 1 30 = true := by decide +kernel

private theorem h40 : slab 47 1 40 = true :=
  slab_join (r := 30) (s := 10) h30 (by decide +kernel)

private theorem h46 : slab 47 1 46 = true :=
  slab_join (r := 40) (s := 6) h40 (by decide +kernel)

private theorem h50 : slab 47 1 50 = true :=
  slab_join (r := 46) (s := 4) h46 (by decide +kernel)

private theorem h54 : slab 47 1 54 = true :=
  slab_join (r := 50) (s := 4) h50 (by decide +kernel)

private theorem h57 : slab 47 1 57 = true :=
  slab_join (r := 54) (s := 3) h54 (by decide +kernel)

private theorem h60 : slab 47 1 60 = true :=
  slab_join (r := 57) (s := 3) h57 (by decide +kernel)

private theorem h62 : slab 47 1 62 = true :=
  slab_join (r := 60) (s := 2) h60 (by decide +kernel)

private theorem h63 : slab 47 1 63 = true :=
  slab_join (r := 62) (s := 1) h62 (by decide +kernel)

theorem checked47 : series 47 1 = true := series_one h63

end Narayana.Word
