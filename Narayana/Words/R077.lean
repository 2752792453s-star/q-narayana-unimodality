module

public import Narayana.WordChunks
import Narayana.Words.R076

@[expose] public section

/-! Kernel evaluation for m = 77, 1 ≤ b ≤ a ≤ 76. -/
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 200000

namespace Narayana.Word

private theorem h13 : slab 77 1 13 = true := by decide +kernel

private theorem h20 : slab 77 1 20 = true :=
  slab_join (r := 13) (s := 7) h13 (by decide +kernel)

private theorem h25 : slab 77 1 25 = true :=
  slab_join (r := 20) (s := 5) h20 (by decide +kernel)

private theorem h29 : slab 77 1 29 = true :=
  slab_join (r := 25) (s := 4) h25 (by decide +kernel)

private theorem h33 : slab 77 1 33 = true :=
  slab_join (r := 29) (s := 4) h29 (by decide +kernel)

private theorem h36 : slab 77 1 36 = true :=
  slab_join (r := 33) (s := 3) h33 (by decide +kernel)

private theorem h39 : slab 77 1 39 = true :=
  slab_join (r := 36) (s := 3) h36 (by decide +kernel)

private theorem h41 : slab 77 1 41 = true :=
  slab_join (r := 39) (s := 2) h39 (by decide +kernel)

private theorem h43 : slab 77 1 43 = true :=
  slab_join (r := 41) (s := 2) h41 (by decide +kernel)

private theorem h45 : slab 77 1 45 = true :=
  slab_join (r := 43) (s := 2) h43 (by decide +kernel)

private theorem h47 : slab 77 1 47 = true :=
  slab_join (r := 45) (s := 2) h45 (by decide +kernel)

private theorem h49 : slab 77 1 49 = true :=
  slab_join (r := 47) (s := 2) h47 (by decide +kernel)

private theorem h50 : slab 77 1 50 = true :=
  slab_join (r := 49) (s := 1) h49 (by decide +kernel)

private theorem h51 : slab 77 1 51 = true :=
  slab_join (r := 50) (s := 1) h50 (by decide +kernel)

private theorem h52 : slab 77 1 52 = true :=
  slab_join (r := 51) (s := 1) h51 (by decide +kernel)

private theorem h53 : slab 77 1 53 = true :=
  slab_join (r := 52) (s := 1) h52 (by decide +kernel)

private theorem h54 : slab 77 1 54 = true :=
  slab_join (r := 53) (s := 1) h53 (by decide +kernel)

private theorem h55 : slab 77 1 55 = true :=
  slab_join (r := 54) (s := 1) h54 (by decide +kernel)

private theorem h56 : slab 77 1 56 = true :=
  slab_join (r := 55) (s := 1) h55 (by decide +kernel)

private theorem h57 : slab 77 1 57 = true :=
  slab_join (r := 56) (s := 1) h56 (by decide +kernel)

private theorem h58 : slab 77 1 58 = true :=
  slab_join (r := 57) (s := 1) h57 (by decide +kernel)

private theorem h59 : slab 77 1 59 = true :=
  slab_join (r := 58) (s := 1) h58 (by decide +kernel)

private theorem h60 : slab 77 1 60 = true :=
  slab_join (r := 59) (s := 1) h59 (by decide +kernel)

private theorem h61 : slab 77 1 61 = true :=
  slab_join (r := 60) (s := 1) h60 (by decide +kernel)

private theorem h62 : slab 77 1 62 = true :=
  slab_join (r := 61) (s := 1) h61 (by decide +kernel)

private theorem h63 : slab 77 1 63 = true :=
  slab_join (r := 62) (s := 1) h62 (by decide +kernel)

private theorem h64 : slab 77 1 64 = true :=
  slab_join (r := 63) (s := 1) h63 (by decide +kernel)

private theorem h65 : slab 77 1 65 = true :=
  slab_join (r := 64) (s := 1) h64 (by decide +kernel)

private theorem h66 : slab 77 1 66 = true :=
  slab_join (r := 65) (s := 1) h65 (by decide +kernel)

private theorem h67 : slab 77 1 67 = true :=
  slab_join (r := 66) (s := 1) h66 (by decide +kernel)

private theorem h68 : slab 77 1 68 = true :=
  slab_join (r := 67) (s := 1) h67 (by decide +kernel)

private theorem h69 : slab 77 1 69 = true :=
  slab_join (r := 68) (s := 1) h68 (by decide +kernel)

private theorem h70 : slab 77 1 70 = true :=
  slab_join (r := 69) (s := 1) h69 (by decide +kernel)

private theorem h71 : slab 77 1 71 = true :=
  slab_join (r := 70) (s := 1) h70 (by decide +kernel)

private theorem h72 : slab 77 1 72 = true :=
  slab_join (r := 71) (s := 1) h71 (by decide +kernel)

private theorem h73 : slab 77 1 73 = true :=
  slab_join (r := 72) (s := 1) h72 (by decide +kernel)

private theorem h74 : slab 77 1 74 = true :=
  slab_join (r := 73) (s := 1) h73 (by decide +kernel)

private theorem h75 : slab 77 1 75 = true :=
  slab_join (r := 74) (s := 1) h74 (by decide +kernel)

private theorem h76 : slab 77 1 76 = true :=
  slab_join (r := 75) (s := 1) h75 (by decide +kernel)

theorem checked77 : series 77 1 = true := series_one h76

end Narayana.Word
