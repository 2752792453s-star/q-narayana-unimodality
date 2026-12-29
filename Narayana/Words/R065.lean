module

public import Narayana.WordChunks
import Narayana.Words.R064

@[expose] public section

/-! Kernel evaluation for m = 65, 1 ≤ b ≤ a ≤ 64. -/
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 200000

namespace Narayana.Word

private theorem h18 : slab 65 1 18 = true := by decide +kernel

private theorem h27 : slab 65 1 27 = true :=
  slab_join (r := 18) (s := 9) h18 (by decide +kernel)

private theorem h33 : slab 65 1 33 = true :=
  slab_join (r := 27) (s := 6) h27 (by decide +kernel)

private theorem h38 : slab 65 1 38 = true :=
  slab_join (r := 33) (s := 5) h33 (by decide +kernel)

private theorem h42 : slab 65 1 42 = true :=
  slab_join (r := 38) (s := 4) h38 (by decide +kernel)

private theorem h45 : slab 65 1 45 = true :=
  slab_join (r := 42) (s := 3) h42 (by decide +kernel)

private theorem h48 : slab 65 1 48 = true :=
  slab_join (r := 45) (s := 3) h45 (by decide +kernel)

private theorem h50 : slab 65 1 50 = true :=
  slab_join (r := 48) (s := 2) h48 (by decide +kernel)

private theorem h52 : slab 65 1 52 = true :=
  slab_join (r := 50) (s := 2) h50 (by decide +kernel)

private theorem h54 : slab 65 1 54 = true :=
  slab_join (r := 52) (s := 2) h52 (by decide +kernel)

private theorem h56 : slab 65 1 56 = true :=
  slab_join (r := 54) (s := 2) h54 (by decide +kernel)

private theorem h58 : slab 65 1 58 = true :=
  slab_join (r := 56) (s := 2) h56 (by decide +kernel)

private theorem h59 : slab 65 1 59 = true :=
  slab_join (r := 58) (s := 1) h58 (by decide +kernel)

private theorem h60 : slab 65 1 60 = true :=
  slab_join (r := 59) (s := 1) h59 (by decide +kernel)

private theorem h61 : slab 65 1 61 = true :=
  slab_join (r := 60) (s := 1) h60 (by decide +kernel)

private theorem h62 : slab 65 1 62 = true :=
  slab_join (r := 61) (s := 1) h61 (by decide +kernel)

private theorem h63 : slab 65 1 63 = true :=
  slab_join (r := 62) (s := 1) h62 (by decide +kernel)

private theorem h64 : slab 65 1 64 = true :=
  slab_join (r := 63) (s := 1) h63 (by decide +kernel)

theorem checked65 : series 65 1 = true := series_one h64

end Narayana.Word
