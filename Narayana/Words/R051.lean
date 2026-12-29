module

public import Narayana.WordChunks
import Narayana.Words.R050

@[expose] public section

/-! Kernel evaluation for m = 51, 1 ≤ b ≤ a ≤ 63. -/
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 200000

namespace Narayana.Word

private theorem h27 : slab 51 1 27 = true := by decide +kernel

private theorem h37 : slab 51 1 37 = true :=
  slab_join (r := 27) (s := 10) h27 (by decide +kernel)

private theorem h43 : slab 51 1 43 = true :=
  slab_join (r := 37) (s := 6) h37 (by decide +kernel)

private theorem h48 : slab 51 1 48 = true :=
  slab_join (r := 43) (s := 5) h43 (by decide +kernel)

private theorem h52 : slab 51 1 52 = true :=
  slab_join (r := 48) (s := 4) h48 (by decide +kernel)

private theorem h55 : slab 51 1 55 = true :=
  slab_join (r := 52) (s := 3) h52 (by decide +kernel)

private theorem h58 : slab 51 1 58 = true :=
  slab_join (r := 55) (s := 3) h55 (by decide +kernel)

private theorem h60 : slab 51 1 60 = true :=
  slab_join (r := 58) (s := 2) h58 (by decide +kernel)

private theorem h62 : slab 51 1 62 = true :=
  slab_join (r := 60) (s := 2) h60 (by decide +kernel)

private theorem h63 : slab 51 1 63 = true :=
  slab_join (r := 62) (s := 1) h62 (by decide +kernel)

theorem checked51 : series 51 1 = true := series_one h63

end Narayana.Word
