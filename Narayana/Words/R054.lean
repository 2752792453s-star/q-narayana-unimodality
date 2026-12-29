module

public import Narayana.WordChunks
import Narayana.Words.R053

@[expose] public section

/-! Kernel evaluation for m = 54, 1 ≤ b ≤ a ≤ 63. -/
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 200000

namespace Narayana.Word

private theorem h25 : slab 54 1 25 = true := by decide +kernel

private theorem h35 : slab 54 1 35 = true :=
  slab_join (r := 25) (s := 10) h25 (by decide +kernel)

private theorem h41 : slab 54 1 41 = true :=
  slab_join (r := 35) (s := 6) h35 (by decide +kernel)

private theorem h46 : slab 54 1 46 = true :=
  slab_join (r := 41) (s := 5) h41 (by decide +kernel)

private theorem h50 : slab 54 1 50 = true :=
  slab_join (r := 46) (s := 4) h46 (by decide +kernel)

private theorem h53 : slab 54 1 53 = true :=
  slab_join (r := 50) (s := 3) h50 (by decide +kernel)

private theorem h56 : slab 54 1 56 = true :=
  slab_join (r := 53) (s := 3) h53 (by decide +kernel)

private theorem h58 : slab 54 1 58 = true :=
  slab_join (r := 56) (s := 2) h56 (by decide +kernel)

private theorem h60 : slab 54 1 60 = true :=
  slab_join (r := 58) (s := 2) h58 (by decide +kernel)

private theorem h62 : slab 54 1 62 = true :=
  slab_join (r := 60) (s := 2) h60 (by decide +kernel)

private theorem h63 : slab 54 1 63 = true :=
  slab_join (r := 62) (s := 1) h62 (by decide +kernel)

theorem checked54 : series 54 1 = true := series_one h63

end Narayana.Word
