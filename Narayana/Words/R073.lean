module

public import Narayana.WordChunks
import Narayana.Words.R072

@[expose] public section

/-! Kernel evaluation for m = 73, 1 ≤ b ≤ a ≤ 72. -/
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 200000

namespace Narayana.Word

private theorem h14 : slab 73 1 14 = true := by decide +kernel

private theorem h22 : slab 73 1 22 = true :=
  slab_join (r := 14) (s := 8) h14 (by decide +kernel)

private theorem h28 : slab 73 1 28 = true :=
  slab_join (r := 22) (s := 6) h22 (by decide +kernel)

private theorem h32 : slab 73 1 32 = true :=
  slab_join (r := 28) (s := 4) h28 (by decide +kernel)

private theorem h36 : slab 73 1 36 = true :=
  slab_join (r := 32) (s := 4) h32 (by decide +kernel)

private theorem h39 : slab 73 1 39 = true :=
  slab_join (r := 36) (s := 3) h36 (by decide +kernel)

private theorem h42 : slab 73 1 42 = true :=
  slab_join (r := 39) (s := 3) h39 (by decide +kernel)

private theorem h44 : slab 73 1 44 = true :=
  slab_join (r := 42) (s := 2) h42 (by decide +kernel)

private theorem h46 : slab 73 1 46 = true :=
  slab_join (r := 44) (s := 2) h44 (by decide +kernel)

private theorem h48 : slab 73 1 48 = true :=
  slab_join (r := 46) (s := 2) h46 (by decide +kernel)

private theorem h50 : slab 73 1 50 = true :=
  slab_join (r := 48) (s := 2) h48 (by decide +kernel)

private theorem h52 : slab 73 1 52 = true :=
  slab_join (r := 50) (s := 2) h50 (by decide +kernel)

private theorem h53 : slab 73 1 53 = true :=
  slab_join (r := 52) (s := 1) h52 (by decide +kernel)

private theorem h54 : slab 73 1 54 = true :=
  slab_join (r := 53) (s := 1) h53 (by decide +kernel)

private theorem h55 : slab 73 1 55 = true :=
  slab_join (r := 54) (s := 1) h54 (by decide +kernel)

private theorem h56 : slab 73 1 56 = true :=
  slab_join (r := 55) (s := 1) h55 (by decide +kernel)

private theorem h57 : slab 73 1 57 = true :=
  slab_join (r := 56) (s := 1) h56 (by decide +kernel)

private theorem h58 : slab 73 1 58 = true :=
  slab_join (r := 57) (s := 1) h57 (by decide +kernel)

private theorem h59 : slab 73 1 59 = true :=
  slab_join (r := 58) (s := 1) h58 (by decide +kernel)

private theorem h60 : slab 73 1 60 = true :=
  slab_join (r := 59) (s := 1) h59 (by decide +kernel)

private theorem h61 : slab 73 1 61 = true :=
  slab_join (r := 60) (s := 1) h60 (by decide +kernel)

private theorem h62 : slab 73 1 62 = true :=
  slab_join (r := 61) (s := 1) h61 (by decide +kernel)

private theorem h63 : slab 73 1 63 = true :=
  slab_join (r := 62) (s := 1) h62 (by decide +kernel)

private theorem h64 : slab 73 1 64 = true :=
  slab_join (r := 63) (s := 1) h63 (by decide +kernel)

private theorem h65 : slab 73 1 65 = true :=
  slab_join (r := 64) (s := 1) h64 (by decide +kernel)

private theorem h66 : slab 73 1 66 = true :=
  slab_join (r := 65) (s := 1) h65 (by decide +kernel)

private theorem h67 : slab 73 1 67 = true :=
  slab_join (r := 66) (s := 1) h66 (by decide +kernel)

private theorem h68 : slab 73 1 68 = true :=
  slab_join (r := 67) (s := 1) h67 (by decide +kernel)

private theorem h69 : slab 73 1 69 = true :=
  slab_join (r := 68) (s := 1) h68 (by decide +kernel)

private theorem h70 : slab 73 1 70 = true :=
  slab_join (r := 69) (s := 1) h69 (by decide +kernel)

private theorem h71 : slab 73 1 71 = true :=
  slab_join (r := 70) (s := 1) h70 (by decide +kernel)

private theorem h72 : slab 73 1 72 = true :=
  slab_join (r := 71) (s := 1) h71 (by decide +kernel)

theorem checked73 : series 73 1 = true := series_one h72

end Narayana.Word
