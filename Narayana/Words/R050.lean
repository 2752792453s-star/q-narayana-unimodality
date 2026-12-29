module

public import Narayana.WordChunks
import Narayana.Words.R049

@[expose] public section

/-! Kernel evaluation for m = 50, 1 ≤ b ≤ a ≤ 63. -/
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 200000

namespace Narayana.Word

private theorem h28 : slab 50 1 28 = true := by decide +kernel

private theorem h38 : slab 50 1 38 = true :=
  slab_join (r := 28) (s := 10) h28 (by decide +kernel)

private theorem h44 : slab 50 1 44 = true :=
  slab_join (r := 38) (s := 6) h38 (by decide +kernel)

private theorem h49 : slab 50 1 49 = true :=
  slab_join (r := 44) (s := 5) h44 (by decide +kernel)

private theorem h53 : slab 50 1 53 = true :=
  slab_join (r := 49) (s := 4) h49 (by decide +kernel)

private theorem h56 : slab 50 1 56 = true :=
  slab_join (r := 53) (s := 3) h53 (by decide +kernel)

private theorem h58 : slab 50 1 58 = true :=
  slab_join (r := 56) (s := 2) h56 (by decide +kernel)

private theorem h60 : slab 50 1 60 = true :=
  slab_join (r := 58) (s := 2) h58 (by decide +kernel)

private theorem h62 : slab 50 1 62 = true :=
  slab_join (r := 60) (s := 2) h60 (by decide +kernel)

private theorem h63 : slab 50 1 63 = true :=
  slab_join (r := 62) (s := 1) h62 (by decide +kernel)

theorem checked50 : series 50 1 = true := series_one h63

end Narayana.Word
