module

public import Narayana.WordChunks
import Narayana.Words.R043

@[expose] public section

/-! Kernel evaluation for m = 44, 1 ≤ b ≤ a ≤ 63. -/
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 200000

namespace Narayana.Word

private theorem h32 : slab 44 1 32 = true := by decide +kernel

private theorem h42 : slab 44 1 42 = true :=
  slab_join (r := 32) (s := 10) h32 (by decide +kernel)

private theorem h48 : slab 44 1 48 = true :=
  slab_join (r := 42) (s := 6) h42 (by decide +kernel)

private theorem h52 : slab 44 1 52 = true :=
  slab_join (r := 48) (s := 4) h48 (by decide +kernel)

private theorem h56 : slab 44 1 56 = true :=
  slab_join (r := 52) (s := 4) h52 (by decide +kernel)

private theorem h59 : slab 44 1 59 = true :=
  slab_join (r := 56) (s := 3) h56 (by decide +kernel)

private theorem h61 : slab 44 1 61 = true :=
  slab_join (r := 59) (s := 2) h59 (by decide +kernel)

private theorem h63 : slab 44 1 63 = true :=
  slab_join (r := 61) (s := 2) h61 (by decide +kernel)

theorem checked44 : series 44 1 = true := series_one h63

end Narayana.Word
