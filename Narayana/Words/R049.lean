module

public import Narayana.WordChunks
import Narayana.Words.R048

@[expose] public section

/-! Kernel evaluation for m = 49, 1 ≤ b ≤ a ≤ 63. -/
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 200000

namespace Narayana.Word

private theorem h28 : slab 49 1 28 = true := by decide +kernel

private theorem h38 : slab 49 1 38 = true :=
  slab_join (r := 28) (s := 10) h28 (by decide +kernel)

private theorem h44 : slab 49 1 44 = true :=
  slab_join (r := 38) (s := 6) h38 (by decide +kernel)

private theorem h49 : slab 49 1 49 = true :=
  slab_join (r := 44) (s := 5) h44 (by decide +kernel)

private theorem h53 : slab 49 1 53 = true :=
  slab_join (r := 49) (s := 4) h49 (by decide +kernel)

private theorem h56 : slab 49 1 56 = true :=
  slab_join (r := 53) (s := 3) h53 (by decide +kernel)

private theorem h59 : slab 49 1 59 = true :=
  slab_join (r := 56) (s := 3) h56 (by decide +kernel)

private theorem h61 : slab 49 1 61 = true :=
  slab_join (r := 59) (s := 2) h59 (by decide +kernel)

private theorem h63 : slab 49 1 63 = true :=
  slab_join (r := 61) (s := 2) h61 (by decide +kernel)

theorem checked49 : series 49 1 = true := series_one h63

end Narayana.Word
