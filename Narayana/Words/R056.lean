module

public import Narayana.WordChunks
import Narayana.Words.R055

@[expose] public section

/-! Kernel evaluation for m = 56, 1 ≤ b ≤ a ≤ 63. -/
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 200000

namespace Narayana.Word

private theorem h24 : slab 56 1 24 = true := by decide +kernel

private theorem h33 : slab 56 1 33 = true :=
  slab_join (r := 24) (s := 9) h24 (by decide +kernel)

private theorem h39 : slab 56 1 39 = true :=
  slab_join (r := 33) (s := 6) h33 (by decide +kernel)

private theorem h44 : slab 56 1 44 = true :=
  slab_join (r := 39) (s := 5) h39 (by decide +kernel)

private theorem h48 : slab 56 1 48 = true :=
  slab_join (r := 44) (s := 4) h44 (by decide +kernel)

private theorem h51 : slab 56 1 51 = true :=
  slab_join (r := 48) (s := 3) h48 (by decide +kernel)

private theorem h54 : slab 56 1 54 = true :=
  slab_join (r := 51) (s := 3) h51 (by decide +kernel)

private theorem h56 : slab 56 1 56 = true :=
  slab_join (r := 54) (s := 2) h54 (by decide +kernel)

private theorem h58 : slab 56 1 58 = true :=
  slab_join (r := 56) (s := 2) h56 (by decide +kernel)

private theorem h60 : slab 56 1 60 = true :=
  slab_join (r := 58) (s := 2) h58 (by decide +kernel)

private theorem h62 : slab 56 1 62 = true :=
  slab_join (r := 60) (s := 2) h60 (by decide +kernel)

private theorem h63 : slab 56 1 63 = true :=
  slab_join (r := 62) (s := 1) h62 (by decide +kernel)

theorem checked56 : series 56 1 = true := series_one h63

end Narayana.Word
