module

public import Narayana.WordChunks
import Narayana.Words.R079

@[expose] public section

/-! Kernel evaluation for m = 80, 1 ≤ b ≤ a ≤ 79. -/
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 200000

namespace Narayana.Word

private theorem h11 : slab 80 1 11 = true := by decide +kernel

private theorem h18 : slab 80 1 18 = true :=
  slab_join (r := 11) (s := 7) h11 (by decide +kernel)

private theorem h23 : slab 80 1 23 = true :=
  slab_join (r := 18) (s := 5) h18 (by decide +kernel)

private theorem h27 : slab 80 1 27 = true :=
  slab_join (r := 23) (s := 4) h23 (by decide +kernel)

private theorem h31 : slab 80 1 31 = true :=
  slab_join (r := 27) (s := 4) h27 (by decide +kernel)

private theorem h34 : slab 80 1 34 = true :=
  slab_join (r := 31) (s := 3) h31 (by decide +kernel)

private theorem h37 : slab 80 1 37 = true :=
  slab_join (r := 34) (s := 3) h34 (by decide +kernel)

private theorem h39 : slab 80 1 39 = true :=
  slab_join (r := 37) (s := 2) h37 (by decide +kernel)

private theorem h41 : slab 80 1 41 = true :=
  slab_join (r := 39) (s := 2) h39 (by decide +kernel)

private theorem h43 : slab 80 1 43 = true :=
  slab_join (r := 41) (s := 2) h41 (by decide +kernel)

private theorem h45 : slab 80 1 45 = true :=
  slab_join (r := 43) (s := 2) h43 (by decide +kernel)

private theorem h47 : slab 80 1 47 = true :=
  slab_join (r := 45) (s := 2) h45 (by decide +kernel)

private theorem h48 : slab 80 1 48 = true :=
  slab_join (r := 47) (s := 1) h47 (by decide +kernel)

private theorem h49 : slab 80 1 49 = true :=
  slab_join (r := 48) (s := 1) h48 (by decide +kernel)

private theorem h50 : slab 80 1 50 = true :=
  slab_join (r := 49) (s := 1) h49 (by decide +kernel)

private theorem h51 : slab 80 1 51 = true :=
  slab_join (r := 50) (s := 1) h50 (by decide +kernel)

private theorem h52 : slab 80 1 52 = true :=
  slab_join (r := 51) (s := 1) h51 (by decide +kernel)

private theorem h53 : slab 80 1 53 = true :=
  slab_join (r := 52) (s := 1) h52 (by decide +kernel)

private theorem h54 : slab 80 1 54 = true :=
  slab_join (r := 53) (s := 1) h53 (by decide +kernel)

private theorem h55 : slab 80 1 55 = true :=
  slab_join (r := 54) (s := 1) h54 (by decide +kernel)

private theorem h56 : slab 80 1 56 = true :=
  slab_join (r := 55) (s := 1) h55 (by decide +kernel)

private theorem h57 : slab 80 1 57 = true :=
  slab_join (r := 56) (s := 1) h56 (by decide +kernel)

private theorem h58 : slab 80 1 58 = true :=
  slab_join (r := 57) (s := 1) h57 (by decide +kernel)

private theorem h59 : slab 80 1 59 = true :=
  slab_join (r := 58) (s := 1) h58 (by decide +kernel)

private theorem h60 : slab 80 1 60 = true :=
  slab_join (r := 59) (s := 1) h59 (by decide +kernel)

private theorem h61 : slab 80 1 61 = true :=
  slab_join (r := 60) (s := 1) h60 (by decide +kernel)

private theorem h62 : slab 80 1 62 = true :=
  slab_join (r := 61) (s := 1) h61 (by decide +kernel)

private theorem h63 : slab 80 1 63 = true :=
  slab_join (r := 62) (s := 1) h62 (by decide +kernel)

private theorem h64 : slab 80 1 64 = true :=
  slab_join (r := 63) (s := 1) h63 (by decide +kernel)

private theorem h65 : slab 80 1 65 = true :=
  slab_join (r := 64) (s := 1) h64 (by decide +kernel)

private theorem h66 : slab 80 1 66 = true :=
  slab_join (r := 65) (s := 1) h65 (by decide +kernel)

private theorem h67 : slab 80 1 67 = true :=
  slab_join (r := 66) (s := 1) h66 (by decide +kernel)

private theorem h68 : slab 80 1 68 = true :=
  slab_join (r := 67) (s := 1) h67 (by decide +kernel)

private theorem h69 : slab 80 1 69 = true :=
  slab_join (r := 68) (s := 1) h68 (by decide +kernel)

private theorem h70 : slab 80 1 70 = true :=
  slab_join (r := 69) (s := 1) h69 (by decide +kernel)

private theorem h71 : slab 80 1 71 = true :=
  slab_join (r := 70) (s := 1) h70 (by decide +kernel)

private theorem h72 : slab 80 1 72 = true :=
  slab_join (r := 71) (s := 1) h71 (by decide +kernel)

private theorem h73 : slab 80 1 73 = true :=
  slab_join (r := 72) (s := 1) h72 (by decide +kernel)

private theorem h74 : slab 80 1 74 = true :=
  slab_join (r := 73) (s := 1) h73 (by decide +kernel)

private theorem h75 : slab 80 1 75 = true :=
  slab_join (r := 74) (s := 1) h74 (by decide +kernel)

private theorem h76 : slab 80 1 76 = true :=
  slab_join (r := 75) (s := 1) h75 (by decide +kernel)

private theorem h77 : slab 80 1 77 = true :=
  slab_join (r := 76) (s := 1) h76 (by decide +kernel)

private theorem h78 : slab 80 1 78 = true :=
  slab_join (r := 77) (s := 1) h77 (by decide +kernel)

private theorem h79 : slab 80 1 79 = true :=
  slab_join (r := 78) (s := 1) h78 (by decide +kernel)

theorem checked80 : series 80 1 = true := series_one h79

end Narayana.Word
