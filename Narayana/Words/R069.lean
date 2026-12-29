module

public import Narayana.WordChunks
import Narayana.Words.R068

@[expose] public section

/-! Kernel evaluation for m = 69, 1 ≤ b ≤ a ≤ 68. -/
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 200000

namespace Narayana.Word

private theorem h16 : slab 69 1 16 = true := by decide +kernel

private theorem h24 : slab 69 1 24 = true :=
  slab_join (r := 16) (s := 8) h16 (by decide +kernel)

private theorem h30 : slab 69 1 30 = true :=
  slab_join (r := 24) (s := 6) h24 (by decide +kernel)

private theorem h35 : slab 69 1 35 = true :=
  slab_join (r := 30) (s := 5) h30 (by decide +kernel)

private theorem h39 : slab 69 1 39 = true :=
  slab_join (r := 35) (s := 4) h35 (by decide +kernel)

private theorem h42 : slab 69 1 42 = true :=
  slab_join (r := 39) (s := 3) h39 (by decide +kernel)

private theorem h45 : slab 69 1 45 = true :=
  slab_join (r := 42) (s := 3) h42 (by decide +kernel)

private theorem h47 : slab 69 1 47 = true :=
  slab_join (r := 45) (s := 2) h45 (by decide +kernel)

private theorem h49 : slab 69 1 49 = true :=
  slab_join (r := 47) (s := 2) h47 (by decide +kernel)

private theorem h51 : slab 69 1 51 = true :=
  slab_join (r := 49) (s := 2) h49 (by decide +kernel)

private theorem h53 : slab 69 1 53 = true :=
  slab_join (r := 51) (s := 2) h51 (by decide +kernel)

private theorem h55 : slab 69 1 55 = true :=
  slab_join (r := 53) (s := 2) h53 (by decide +kernel)

private theorem h56 : slab 69 1 56 = true :=
  slab_join (r := 55) (s := 1) h55 (by decide +kernel)

private theorem h57 : slab 69 1 57 = true :=
  slab_join (r := 56) (s := 1) h56 (by decide +kernel)

private theorem h58 : slab 69 1 58 = true :=
  slab_join (r := 57) (s := 1) h57 (by decide +kernel)

private theorem h59 : slab 69 1 59 = true :=
  slab_join (r := 58) (s := 1) h58 (by decide +kernel)

private theorem h60 : slab 69 1 60 = true :=
  slab_join (r := 59) (s := 1) h59 (by decide +kernel)

private theorem h61 : slab 69 1 61 = true :=
  slab_join (r := 60) (s := 1) h60 (by decide +kernel)

private theorem h62 : slab 69 1 62 = true :=
  slab_join (r := 61) (s := 1) h61 (by decide +kernel)

private theorem h63 : slab 69 1 63 = true :=
  slab_join (r := 62) (s := 1) h62 (by decide +kernel)

private theorem h64 : slab 69 1 64 = true :=
  slab_join (r := 63) (s := 1) h63 (by decide +kernel)

private theorem h65 : slab 69 1 65 = true :=
  slab_join (r := 64) (s := 1) h64 (by decide +kernel)

private theorem h66 : slab 69 1 66 = true :=
  slab_join (r := 65) (s := 1) h65 (by decide +kernel)

private theorem h67 : slab 69 1 67 = true :=
  slab_join (r := 66) (s := 1) h66 (by decide +kernel)

private theorem h68 : slab 69 1 68 = true :=
  slab_join (r := 67) (s := 1) h67 (by decide +kernel)

theorem checked69 : series 69 1 = true := series_one h68

end Narayana.Word
