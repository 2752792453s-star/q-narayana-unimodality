module

public import Narayana.WordChunks
import Narayana.Words.R065

@[expose] public section

/-! Kernel evaluation for m = 66, 1 ≤ b ≤ a ≤ 65. -/
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 200000

namespace Narayana.Word

private theorem h18 : slab 66 1 18 = true := by decide +kernel

private theorem h27 : slab 66 1 27 = true :=
  slab_join (r := 18) (s := 9) h18 (by decide +kernel)

private theorem h33 : slab 66 1 33 = true :=
  slab_join (r := 27) (s := 6) h27 (by decide +kernel)

private theorem h37 : slab 66 1 37 = true :=
  slab_join (r := 33) (s := 4) h33 (by decide +kernel)

private theorem h41 : slab 66 1 41 = true :=
  slab_join (r := 37) (s := 4) h37 (by decide +kernel)

private theorem h44 : slab 66 1 44 = true :=
  slab_join (r := 41) (s := 3) h41 (by decide +kernel)

private theorem h47 : slab 66 1 47 = true :=
  slab_join (r := 44) (s := 3) h44 (by decide +kernel)

private theorem h49 : slab 66 1 49 = true :=
  slab_join (r := 47) (s := 2) h47 (by decide +kernel)

private theorem h51 : slab 66 1 51 = true :=
  slab_join (r := 49) (s := 2) h49 (by decide +kernel)

private theorem h53 : slab 66 1 53 = true :=
  slab_join (r := 51) (s := 2) h51 (by decide +kernel)

private theorem h55 : slab 66 1 55 = true :=
  slab_join (r := 53) (s := 2) h53 (by decide +kernel)

private theorem h57 : slab 66 1 57 = true :=
  slab_join (r := 55) (s := 2) h55 (by decide +kernel)

private theorem h58 : slab 66 1 58 = true :=
  slab_join (r := 57) (s := 1) h57 (by decide +kernel)

private theorem h59 : slab 66 1 59 = true :=
  slab_join (r := 58) (s := 1) h58 (by decide +kernel)

private theorem h60 : slab 66 1 60 = true :=
  slab_join (r := 59) (s := 1) h59 (by decide +kernel)

private theorem h61 : slab 66 1 61 = true :=
  slab_join (r := 60) (s := 1) h60 (by decide +kernel)

private theorem h62 : slab 66 1 62 = true :=
  slab_join (r := 61) (s := 1) h61 (by decide +kernel)

private theorem h63 : slab 66 1 63 = true :=
  slab_join (r := 62) (s := 1) h62 (by decide +kernel)

private theorem h64 : slab 66 1 64 = true :=
  slab_join (r := 63) (s := 1) h63 (by decide +kernel)

private theorem h65 : slab 66 1 65 = true :=
  slab_join (r := 64) (s := 1) h64 (by decide +kernel)

theorem checked66 : series 66 1 = true := series_one h65

end Narayana.Word
