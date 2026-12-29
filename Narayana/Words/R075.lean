module

public import Narayana.WordChunks
import Narayana.Words.R074

@[expose] public section

/-! Kernel evaluation for m = 75, 1 ≤ b ≤ a ≤ 74. -/
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 200000

namespace Narayana.Word

private theorem h13 : slab 75 1 13 = true := by decide +kernel

private theorem h21 : slab 75 1 21 = true :=
  slab_join (r := 13) (s := 8) h13 (by decide +kernel)

private theorem h26 : slab 75 1 26 = true :=
  slab_join (r := 21) (s := 5) h21 (by decide +kernel)

private theorem h30 : slab 75 1 30 = true :=
  slab_join (r := 26) (s := 4) h26 (by decide +kernel)

private theorem h34 : slab 75 1 34 = true :=
  slab_join (r := 30) (s := 4) h30 (by decide +kernel)

private theorem h37 : slab 75 1 37 = true :=
  slab_join (r := 34) (s := 3) h34 (by decide +kernel)

private theorem h40 : slab 75 1 40 = true :=
  slab_join (r := 37) (s := 3) h37 (by decide +kernel)

private theorem h42 : slab 75 1 42 = true :=
  slab_join (r := 40) (s := 2) h40 (by decide +kernel)

private theorem h44 : slab 75 1 44 = true :=
  slab_join (r := 42) (s := 2) h42 (by decide +kernel)

private theorem h46 : slab 75 1 46 = true :=
  slab_join (r := 44) (s := 2) h44 (by decide +kernel)

private theorem h48 : slab 75 1 48 = true :=
  slab_join (r := 46) (s := 2) h46 (by decide +kernel)

private theorem h50 : slab 75 1 50 = true :=
  slab_join (r := 48) (s := 2) h48 (by decide +kernel)

private theorem h51 : slab 75 1 51 = true :=
  slab_join (r := 50) (s := 1) h50 (by decide +kernel)

private theorem h52 : slab 75 1 52 = true :=
  slab_join (r := 51) (s := 1) h51 (by decide +kernel)

private theorem h53 : slab 75 1 53 = true :=
  slab_join (r := 52) (s := 1) h52 (by decide +kernel)

private theorem h54 : slab 75 1 54 = true :=
  slab_join (r := 53) (s := 1) h53 (by decide +kernel)

private theorem h55 : slab 75 1 55 = true :=
  slab_join (r := 54) (s := 1) h54 (by decide +kernel)

private theorem h56 : slab 75 1 56 = true :=
  slab_join (r := 55) (s := 1) h55 (by decide +kernel)

private theorem h57 : slab 75 1 57 = true :=
  slab_join (r := 56) (s := 1) h56 (by decide +kernel)

private theorem h58 : slab 75 1 58 = true :=
  slab_join (r := 57) (s := 1) h57 (by decide +kernel)

private theorem h59 : slab 75 1 59 = true :=
  slab_join (r := 58) (s := 1) h58 (by decide +kernel)

private theorem h60 : slab 75 1 60 = true :=
  slab_join (r := 59) (s := 1) h59 (by decide +kernel)

private theorem h61 : slab 75 1 61 = true :=
  slab_join (r := 60) (s := 1) h60 (by decide +kernel)

private theorem h62 : slab 75 1 62 = true :=
  slab_join (r := 61) (s := 1) h61 (by decide +kernel)

private theorem h63 : slab 75 1 63 = true :=
  slab_join (r := 62) (s := 1) h62 (by decide +kernel)

private theorem h64 : slab 75 1 64 = true :=
  slab_join (r := 63) (s := 1) h63 (by decide +kernel)

private theorem h65 : slab 75 1 65 = true :=
  slab_join (r := 64) (s := 1) h64 (by decide +kernel)

private theorem h66 : slab 75 1 66 = true :=
  slab_join (r := 65) (s := 1) h65 (by decide +kernel)

private theorem h67 : slab 75 1 67 = true :=
  slab_join (r := 66) (s := 1) h66 (by decide +kernel)

private theorem h68 : slab 75 1 68 = true :=
  slab_join (r := 67) (s := 1) h67 (by decide +kernel)

private theorem h69 : slab 75 1 69 = true :=
  slab_join (r := 68) (s := 1) h68 (by decide +kernel)

private theorem h70 : slab 75 1 70 = true :=
  slab_join (r := 69) (s := 1) h69 (by decide +kernel)

private theorem h71 : slab 75 1 71 = true :=
  slab_join (r := 70) (s := 1) h70 (by decide +kernel)

private theorem h72 : slab 75 1 72 = true :=
  slab_join (r := 71) (s := 1) h71 (by decide +kernel)

private theorem h73 : slab 75 1 73 = true :=
  slab_join (r := 72) (s := 1) h72 (by decide +kernel)

private theorem h74 : slab 75 1 74 = true :=
  slab_join (r := 73) (s := 1) h73 (by decide +kernel)

theorem checked75 : series 75 1 = true := series_one h74

end Narayana.Word
