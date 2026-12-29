module

public import Narayana.WordChunks
import Narayana.Words.R081

@[expose] public section

/-! Kernel evaluation for m = 82, 1 ≤ b ≤ a ≤ 81. -/
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 200000

namespace Narayana.Word

private theorem h11 : slab 82 1 11 = true := by decide +kernel

private theorem h18 : slab 82 1 18 = true :=
  slab_join (r := 11) (s := 7) h11 (by decide +kernel)

private theorem h23 : slab 82 1 23 = true :=
  slab_join (r := 18) (s := 5) h18 (by decide +kernel)

private theorem h27 : slab 82 1 27 = true :=
  slab_join (r := 23) (s := 4) h23 (by decide +kernel)

private theorem h30 : slab 82 1 30 = true :=
  slab_join (r := 27) (s := 3) h27 (by decide +kernel)

private theorem h33 : slab 82 1 33 = true :=
  slab_join (r := 30) (s := 3) h30 (by decide +kernel)

private theorem h36 : slab 82 1 36 = true :=
  slab_join (r := 33) (s := 3) h33 (by decide +kernel)

private theorem h38 : slab 82 1 38 = true :=
  slab_join (r := 36) (s := 2) h36 (by decide +kernel)

private theorem h40 : slab 82 1 40 = true :=
  slab_join (r := 38) (s := 2) h38 (by decide +kernel)

private theorem h42 : slab 82 1 42 = true :=
  slab_join (r := 40) (s := 2) h40 (by decide +kernel)

private theorem h44 : slab 82 1 44 = true :=
  slab_join (r := 42) (s := 2) h42 (by decide +kernel)

private theorem h46 : slab 82 1 46 = true :=
  slab_join (r := 44) (s := 2) h44 (by decide +kernel)

private theorem h47 : slab 82 1 47 = true :=
  slab_join (r := 46) (s := 1) h46 (by decide +kernel)

private theorem h48 : slab 82 1 48 = true :=
  slab_join (r := 47) (s := 1) h47 (by decide +kernel)

private theorem h49 : slab 82 1 49 = true :=
  slab_join (r := 48) (s := 1) h48 (by decide +kernel)

private theorem h50 : slab 82 1 50 = true :=
  slab_join (r := 49) (s := 1) h49 (by decide +kernel)

private theorem h51 : slab 82 1 51 = true :=
  slab_join (r := 50) (s := 1) h50 (by decide +kernel)

private theorem h52 : slab 82 1 52 = true :=
  slab_join (r := 51) (s := 1) h51 (by decide +kernel)

private theorem h53 : slab 82 1 53 = true :=
  slab_join (r := 52) (s := 1) h52 (by decide +kernel)

private theorem h54 : slab 82 1 54 = true :=
  slab_join (r := 53) (s := 1) h53 (by decide +kernel)

private theorem h55 : slab 82 1 55 = true :=
  slab_join (r := 54) (s := 1) h54 (by decide +kernel)

private theorem h56 : slab 82 1 56 = true :=
  slab_join (r := 55) (s := 1) h55 (by decide +kernel)

private theorem h57 : slab 82 1 57 = true :=
  slab_join (r := 56) (s := 1) h56 (by decide +kernel)

private theorem h58 : slab 82 1 58 = true :=
  slab_join (r := 57) (s := 1) h57 (by decide +kernel)

private theorem h59 : slab 82 1 59 = true :=
  slab_join (r := 58) (s := 1) h58 (by decide +kernel)

private theorem h60 : slab 82 1 60 = true :=
  slab_join (r := 59) (s := 1) h59 (by decide +kernel)

private theorem h61 : slab 82 1 61 = true :=
  slab_join (r := 60) (s := 1) h60 (by decide +kernel)

private theorem h62 : slab 82 1 62 = true :=
  slab_join (r := 61) (s := 1) h61 (by decide +kernel)

private theorem h63 : slab 82 1 63 = true :=
  slab_join (r := 62) (s := 1) h62 (by decide +kernel)

private theorem h64 : slab 82 1 64 = true :=
  slab_join (r := 63) (s := 1) h63 (by decide +kernel)

private theorem h65 : slab 82 1 65 = true :=
  slab_join (r := 64) (s := 1) h64 (by decide +kernel)

private theorem h66 : slab 82 1 66 = true :=
  slab_join (r := 65) (s := 1) h65 (by decide +kernel)

private theorem h67 : slab 82 1 67 = true :=
  slab_join (r := 66) (s := 1) h66 (by decide +kernel)

private theorem h68 : slab 82 1 68 = true :=
  slab_join (r := 67) (s := 1) h67 (by decide +kernel)

private theorem h69 : slab 82 1 69 = true :=
  slab_join (r := 68) (s := 1) h68 (by decide +kernel)

private theorem h70 : slab 82 1 70 = true :=
  slab_join (r := 69) (s := 1) h69 (by decide +kernel)

private theorem h71 : slab 82 1 71 = true :=
  slab_join (r := 70) (s := 1) h70 (by decide +kernel)

private theorem h72 : slab 82 1 72 = true :=
  slab_join (r := 71) (s := 1) h71 (by decide +kernel)

private theorem h73 : slab 82 1 73 = true :=
  slab_join (r := 72) (s := 1) h72 (by decide +kernel)

private theorem h74 : slab 82 1 74 = true :=
  slab_join (r := 73) (s := 1) h73 (by decide +kernel)

private theorem h75 : slab 82 1 75 = true :=
  slab_join (r := 74) (s := 1) h74 (by decide +kernel)

private theorem h76 : slab 82 1 76 = true :=
  slab_join (r := 75) (s := 1) h75 (by decide +kernel)

private theorem h77 : slab 82 1 77 = true :=
  slab_join (r := 76) (s := 1) h76 (by decide +kernel)

private theorem h78 : slab 82 1 78 = true :=
  slab_join (r := 77) (s := 1) h77 (by decide +kernel)

private theorem h79 : slab 82 1 79 = true :=
  slab_join (r := 78) (s := 1) h78 (by decide +kernel)

private theorem h80 : slab 82 1 80 = true :=
  slab_join (r := 79) (s := 1) h79 (by decide +kernel)

private theorem h81 : slab 82 1 81 = true :=
  slab_join (r := 80) (s := 1) h80 (by decide +kernel)

theorem checked82 : series 82 1 = true := series_one h81

end Narayana.Word
