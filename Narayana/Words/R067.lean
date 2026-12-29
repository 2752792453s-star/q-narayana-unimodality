module

public import Narayana.WordChunks
import Narayana.Words.R066

@[expose] public section

/-! Kernel evaluation for m = 67, 1 ≤ b ≤ a ≤ 66. -/
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 200000

namespace Narayana.Word

private theorem h17 : slab 67 1 17 = true := by decide +kernel

private theorem h26 : slab 67 1 26 = true :=
  slab_join (r := 17) (s := 9) h17 (by decide +kernel)

private theorem h32 : slab 67 1 32 = true :=
  slab_join (r := 26) (s := 6) h26 (by decide +kernel)

private theorem h37 : slab 67 1 37 = true :=
  slab_join (r := 32) (s := 5) h32 (by decide +kernel)

private theorem h41 : slab 67 1 41 = true :=
  slab_join (r := 37) (s := 4) h37 (by decide +kernel)

private theorem h44 : slab 67 1 44 = true :=
  slab_join (r := 41) (s := 3) h41 (by decide +kernel)

private theorem h47 : slab 67 1 47 = true :=
  slab_join (r := 44) (s := 3) h44 (by decide +kernel)

private theorem h49 : slab 67 1 49 = true :=
  slab_join (r := 47) (s := 2) h47 (by decide +kernel)

private theorem h51 : slab 67 1 51 = true :=
  slab_join (r := 49) (s := 2) h49 (by decide +kernel)

private theorem h53 : slab 67 1 53 = true :=
  slab_join (r := 51) (s := 2) h51 (by decide +kernel)

private theorem h55 : slab 67 1 55 = true :=
  slab_join (r := 53) (s := 2) h53 (by decide +kernel)

private theorem h57 : slab 67 1 57 = true :=
  slab_join (r := 55) (s := 2) h55 (by decide +kernel)

private theorem h58 : slab 67 1 58 = true :=
  slab_join (r := 57) (s := 1) h57 (by decide +kernel)

private theorem h59 : slab 67 1 59 = true :=
  slab_join (r := 58) (s := 1) h58 (by decide +kernel)

private theorem h60 : slab 67 1 60 = true :=
  slab_join (r := 59) (s := 1) h59 (by decide +kernel)

private theorem h61 : slab 67 1 61 = true :=
  slab_join (r := 60) (s := 1) h60 (by decide +kernel)

private theorem h62 : slab 67 1 62 = true :=
  slab_join (r := 61) (s := 1) h61 (by decide +kernel)

private theorem h63 : slab 67 1 63 = true :=
  slab_join (r := 62) (s := 1) h62 (by decide +kernel)

private theorem h64 : slab 67 1 64 = true :=
  slab_join (r := 63) (s := 1) h63 (by decide +kernel)

private theorem h65 : slab 67 1 65 = true :=
  slab_join (r := 64) (s := 1) h64 (by decide +kernel)

private theorem h66 : slab 67 1 66 = true :=
  slab_join (r := 65) (s := 1) h65 (by decide +kernel)

theorem checked67 : series 67 1 = true := series_one h66

end Narayana.Word
