module

public import Narayana.WordChunks
import Narayana.Words.R042

@[expose] public section

/-! Kernel evaluation for m = 43, 1 ≤ b ≤ a ≤ 63. -/
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 200000

namespace Narayana.Word

private theorem h32 : slab 43 1 32 = true := by decide +kernel

private theorem h42 : slab 43 1 42 = true :=
  slab_join (r := 32) (s := 10) h32 (by decide +kernel)

private theorem h48 : slab 43 1 48 = true :=
  slab_join (r := 42) (s := 6) h42 (by decide +kernel)

private theorem h53 : slab 43 1 53 = true :=
  slab_join (r := 48) (s := 5) h48 (by decide +kernel)

private theorem h56 : slab 43 1 56 = true :=
  slab_join (r := 53) (s := 3) h53 (by decide +kernel)

private theorem h59 : slab 43 1 59 = true :=
  slab_join (r := 56) (s := 3) h56 (by decide +kernel)

private theorem h62 : slab 43 1 62 = true :=
  slab_join (r := 59) (s := 3) h59 (by decide +kernel)

private theorem h63 : slab 43 1 63 = true :=
  slab_join (r := 62) (s := 1) h62 (by decide +kernel)

theorem checked43 : series 43 1 = true := series_one h63

end Narayana.Word
