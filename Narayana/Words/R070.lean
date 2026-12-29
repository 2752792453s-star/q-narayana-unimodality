module

public import Narayana.WordChunks
import Narayana.Words.R069

@[expose] public section

/-! Kernel evaluation for m = 70, 1 ≤ b ≤ a ≤ 69. -/
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 200000

namespace Narayana.Word

private theorem h16 : slab 70 1 16 = true := by decide +kernel

private theorem h24 : slab 70 1 24 = true :=
  slab_join (r := 16) (s := 8) h16 (by decide +kernel)

private theorem h30 : slab 70 1 30 = true :=
  slab_join (r := 24) (s := 6) h24 (by decide +kernel)

private theorem h34 : slab 70 1 34 = true :=
  slab_join (r := 30) (s := 4) h30 (by decide +kernel)

private theorem h38 : slab 70 1 38 = true :=
  slab_join (r := 34) (s := 4) h34 (by decide +kernel)

private theorem h41 : slab 70 1 41 = true :=
  slab_join (r := 38) (s := 3) h38 (by decide +kernel)

private theorem h44 : slab 70 1 44 = true :=
  slab_join (r := 41) (s := 3) h41 (by decide +kernel)

private theorem h46 : slab 70 1 46 = true :=
  slab_join (r := 44) (s := 2) h44 (by decide +kernel)

private theorem h48 : slab 70 1 48 = true :=
  slab_join (r := 46) (s := 2) h46 (by decide +kernel)

private theorem h50 : slab 70 1 50 = true :=
  slab_join (r := 48) (s := 2) h48 (by decide +kernel)

private theorem h52 : slab 70 1 52 = true :=
  slab_join (r := 50) (s := 2) h50 (by decide +kernel)

private theorem h54 : slab 70 1 54 = true :=
  slab_join (r := 52) (s := 2) h52 (by decide +kernel)

private theorem h55 : slab 70 1 55 = true :=
  slab_join (r := 54) (s := 1) h54 (by decide +kernel)

private theorem h56 : slab 70 1 56 = true :=
  slab_join (r := 55) (s := 1) h55 (by decide +kernel)

private theorem h57 : slab 70 1 57 = true :=
  slab_join (r := 56) (s := 1) h56 (by decide +kernel)

private theorem h58 : slab 70 1 58 = true :=
  slab_join (r := 57) (s := 1) h57 (by decide +kernel)

private theorem h59 : slab 70 1 59 = true :=
  slab_join (r := 58) (s := 1) h58 (by decide +kernel)

private theorem h60 : slab 70 1 60 = true :=
  slab_join (r := 59) (s := 1) h59 (by decide +kernel)

private theorem h61 : slab 70 1 61 = true :=
  slab_join (r := 60) (s := 1) h60 (by decide +kernel)

private theorem h62 : slab 70 1 62 = true :=
  slab_join (r := 61) (s := 1) h61 (by decide +kernel)

private theorem h63 : slab 70 1 63 = true :=
  slab_join (r := 62) (s := 1) h62 (by decide +kernel)

private theorem h64 : slab 70 1 64 = true :=
  slab_join (r := 63) (s := 1) h63 (by decide +kernel)

private theorem h65 : slab 70 1 65 = true :=
  slab_join (r := 64) (s := 1) h64 (by decide +kernel)

private theorem h66 : slab 70 1 66 = true :=
  slab_join (r := 65) (s := 1) h65 (by decide +kernel)

private theorem h67 : slab 70 1 67 = true :=
  slab_join (r := 66) (s := 1) h66 (by decide +kernel)

private theorem h68 : slab 70 1 68 = true :=
  slab_join (r := 67) (s := 1) h67 (by decide +kernel)

private theorem h69 : slab 70 1 69 = true :=
  slab_join (r := 68) (s := 1) h68 (by decide +kernel)

theorem checked70 : series 70 1 = true := series_one h69

end Narayana.Word
