module

public import Narayana.WordChunks
import Narayana.Words.R077

@[expose] public section

/-! Kernel evaluation for m = 78, 1 ≤ b ≤ a ≤ 77. -/
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 200000

namespace Narayana.Word

private theorem h12 : slab 78 1 12 = true := by decide +kernel

private theorem h19 : slab 78 1 19 = true :=
  slab_join (r := 12) (s := 7) h12 (by decide +kernel)

private theorem h24 : slab 78 1 24 = true :=
  slab_join (r := 19) (s := 5) h19 (by decide +kernel)

private theorem h28 : slab 78 1 28 = true :=
  slab_join (r := 24) (s := 4) h24 (by decide +kernel)

private theorem h32 : slab 78 1 32 = true :=
  slab_join (r := 28) (s := 4) h28 (by decide +kernel)

private theorem h35 : slab 78 1 35 = true :=
  slab_join (r := 32) (s := 3) h32 (by decide +kernel)

private theorem h38 : slab 78 1 38 = true :=
  slab_join (r := 35) (s := 3) h35 (by decide +kernel)

private theorem h40 : slab 78 1 40 = true :=
  slab_join (r := 38) (s := 2) h38 (by decide +kernel)

private theorem h42 : slab 78 1 42 = true :=
  slab_join (r := 40) (s := 2) h40 (by decide +kernel)

private theorem h44 : slab 78 1 44 = true :=
  slab_join (r := 42) (s := 2) h42 (by decide +kernel)

private theorem h46 : slab 78 1 46 = true :=
  slab_join (r := 44) (s := 2) h44 (by decide +kernel)

private theorem h48 : slab 78 1 48 = true :=
  slab_join (r := 46) (s := 2) h46 (by decide +kernel)

private theorem h49 : slab 78 1 49 = true :=
  slab_join (r := 48) (s := 1) h48 (by decide +kernel)

private theorem h50 : slab 78 1 50 = true :=
  slab_join (r := 49) (s := 1) h49 (by decide +kernel)

private theorem h51 : slab 78 1 51 = true :=
  slab_join (r := 50) (s := 1) h50 (by decide +kernel)

private theorem h52 : slab 78 1 52 = true :=
  slab_join (r := 51) (s := 1) h51 (by decide +kernel)

private theorem h53 : slab 78 1 53 = true :=
  slab_join (r := 52) (s := 1) h52 (by decide +kernel)

private theorem h54 : slab 78 1 54 = true :=
  slab_join (r := 53) (s := 1) h53 (by decide +kernel)

private theorem h55 : slab 78 1 55 = true :=
  slab_join (r := 54) (s := 1) h54 (by decide +kernel)

private theorem h56 : slab 78 1 56 = true :=
  slab_join (r := 55) (s := 1) h55 (by decide +kernel)

private theorem h57 : slab 78 1 57 = true :=
  slab_join (r := 56) (s := 1) h56 (by decide +kernel)

private theorem h58 : slab 78 1 58 = true :=
  slab_join (r := 57) (s := 1) h57 (by decide +kernel)

private theorem h59 : slab 78 1 59 = true :=
  slab_join (r := 58) (s := 1) h58 (by decide +kernel)

private theorem h60 : slab 78 1 60 = true :=
  slab_join (r := 59) (s := 1) h59 (by decide +kernel)

private theorem h61 : slab 78 1 61 = true :=
  slab_join (r := 60) (s := 1) h60 (by decide +kernel)

private theorem h62 : slab 78 1 62 = true :=
  slab_join (r := 61) (s := 1) h61 (by decide +kernel)

private theorem h63 : slab 78 1 63 = true :=
  slab_join (r := 62) (s := 1) h62 (by decide +kernel)

private theorem h64 : slab 78 1 64 = true :=
  slab_join (r := 63) (s := 1) h63 (by decide +kernel)

private theorem h65 : slab 78 1 65 = true :=
  slab_join (r := 64) (s := 1) h64 (by decide +kernel)

private theorem h66 : slab 78 1 66 = true :=
  slab_join (r := 65) (s := 1) h65 (by decide +kernel)

private theorem h67 : slab 78 1 67 = true :=
  slab_join (r := 66) (s := 1) h66 (by decide +kernel)

private theorem h68 : slab 78 1 68 = true :=
  slab_join (r := 67) (s := 1) h67 (by decide +kernel)

private theorem h69 : slab 78 1 69 = true :=
  slab_join (r := 68) (s := 1) h68 (by decide +kernel)

private theorem h70 : slab 78 1 70 = true :=
  slab_join (r := 69) (s := 1) h69 (by decide +kernel)

private theorem h71 : slab 78 1 71 = true :=
  slab_join (r := 70) (s := 1) h70 (by decide +kernel)

private theorem h72 : slab 78 1 72 = true :=
  slab_join (r := 71) (s := 1) h71 (by decide +kernel)

private theorem h73 : slab 78 1 73 = true :=
  slab_join (r := 72) (s := 1) h72 (by decide +kernel)

private theorem h74 : slab 78 1 74 = true :=
  slab_join (r := 73) (s := 1) h73 (by decide +kernel)

private theorem h75 : slab 78 1 75 = true :=
  slab_join (r := 74) (s := 1) h74 (by decide +kernel)

private theorem h76 : slab 78 1 76 = true :=
  slab_join (r := 75) (s := 1) h75 (by decide +kernel)

private theorem h77 : slab 78 1 77 = true :=
  slab_join (r := 76) (s := 1) h76 (by decide +kernel)

theorem checked78 : series 78 1 = true := series_one h77

end Narayana.Word
