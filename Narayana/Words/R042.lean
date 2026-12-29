module

public import Narayana.WordChunks
import Narayana.Words.R041

@[expose] public section

/-! Kernel evaluation for m = 42, 1 ≤ b ≤ a ≤ 63. -/
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 200000

namespace Narayana.Word

private theorem h33 : slab 42 1 33 = true := by decide +kernel

private theorem h43 : slab 42 1 43 = true :=
  slab_join (r := 33) (s := 10) h33 (by decide +kernel)

private theorem h49 : slab 42 1 49 = true :=
  slab_join (r := 43) (s := 6) h43 (by decide +kernel)

private theorem h53 : slab 42 1 53 = true :=
  slab_join (r := 49) (s := 4) h49 (by decide +kernel)

private theorem h57 : slab 42 1 57 = true :=
  slab_join (r := 53) (s := 4) h53 (by decide +kernel)

private theorem h60 : slab 42 1 60 = true :=
  slab_join (r := 57) (s := 3) h57 (by decide +kernel)

private theorem h62 : slab 42 1 62 = true :=
  slab_join (r := 60) (s := 2) h60 (by decide +kernel)

private theorem h63 : slab 42 1 63 = true :=
  slab_join (r := 62) (s := 1) h62 (by decide +kernel)

theorem checked42 : series 42 1 = true := series_one h63

end Narayana.Word
