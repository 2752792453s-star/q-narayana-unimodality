module

public import Narayana.WordChunks
import Narayana.Words.R071

@[expose] public section

/-! Kernel evaluation for m = 72, 1 ≤ b ≤ a ≤ 71. -/
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 200000

namespace Narayana.Word

private theorem h15 : slab 72 1 15 = true := by decide +kernel

private theorem h23 : slab 72 1 23 = true :=
  slab_join (r := 15) (s := 8) h15 (by decide +kernel)

private theorem h29 : slab 72 1 29 = true :=
  slab_join (r := 23) (s := 6) h23 (by decide +kernel)

private theorem h33 : slab 72 1 33 = true :=
  slab_join (r := 29) (s := 4) h29 (by decide +kernel)

private theorem h37 : slab 72 1 37 = true :=
  slab_join (r := 33) (s := 4) h33 (by decide +kernel)

private theorem h40 : slab 72 1 40 = true :=
  slab_join (r := 37) (s := 3) h37 (by decide +kernel)

private theorem h43 : slab 72 1 43 = true :=
  slab_join (r := 40) (s := 3) h40 (by decide +kernel)

private theorem h45 : slab 72 1 45 = true :=
  slab_join (r := 43) (s := 2) h43 (by decide +kernel)

private theorem h47 : slab 72 1 47 = true :=
  slab_join (r := 45) (s := 2) h45 (by decide +kernel)

private theorem h49 : slab 72 1 49 = true :=
  slab_join (r := 47) (s := 2) h47 (by decide +kernel)

private theorem h51 : slab 72 1 51 = true :=
  slab_join (r := 49) (s := 2) h49 (by decide +kernel)

private theorem h53 : slab 72 1 53 = true :=
  slab_join (r := 51) (s := 2) h51 (by decide +kernel)

private theorem h54 : slab 72 1 54 = true :=
  slab_join (r := 53) (s := 1) h53 (by decide +kernel)

private theorem h55 : slab 72 1 55 = true :=
  slab_join (r := 54) (s := 1) h54 (by decide +kernel)

private theorem h56 : slab 72 1 56 = true :=
  slab_join (r := 55) (s := 1) h55 (by decide +kernel)

private theorem h57 : slab 72 1 57 = true :=
  slab_join (r := 56) (s := 1) h56 (by decide +kernel)

private theorem h58 : slab 72 1 58 = true :=
  slab_join (r := 57) (s := 1) h57 (by decide +kernel)

private theorem h59 : slab 72 1 59 = true :=
  slab_join (r := 58) (s := 1) h58 (by decide +kernel)

private theorem h60 : slab 72 1 60 = true :=
  slab_join (r := 59) (s := 1) h59 (by decide +kernel)

private theorem h61 : slab 72 1 61 = true :=
  slab_join (r := 60) (s := 1) h60 (by decide +kernel)

private theorem h62 : slab 72 1 62 = true :=
  slab_join (r := 61) (s := 1) h61 (by decide +kernel)

private theorem h63 : slab 72 1 63 = true :=
  slab_join (r := 62) (s := 1) h62 (by decide +kernel)

private theorem h64 : slab 72 1 64 = true :=
  slab_join (r := 63) (s := 1) h63 (by decide +kernel)

private theorem h65 : slab 72 1 65 = true :=
  slab_join (r := 64) (s := 1) h64 (by decide +kernel)

private theorem h66 : slab 72 1 66 = true :=
  slab_join (r := 65) (s := 1) h65 (by decide +kernel)

private theorem h67 : slab 72 1 67 = true :=
  slab_join (r := 66) (s := 1) h66 (by decide +kernel)

private theorem h68 : slab 72 1 68 = true :=
  slab_join (r := 67) (s := 1) h67 (by decide +kernel)

private theorem h69 : slab 72 1 69 = true :=
  slab_join (r := 68) (s := 1) h68 (by decide +kernel)

private theorem h70 : slab 72 1 70 = true :=
  slab_join (r := 69) (s := 1) h69 (by decide +kernel)

private theorem h71 : slab 72 1 71 = true :=
  slab_join (r := 70) (s := 1) h70 (by decide +kernel)

theorem checked72 : series 72 1 = true := series_one h71

end Narayana.Word
