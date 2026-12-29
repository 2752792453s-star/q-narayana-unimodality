module

public import Narayana.WordChunks
import Narayana.Words.R067

@[expose] public section

/-! Kernel evaluation for m = 68, 1 ≤ b ≤ a ≤ 67. -/
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 200000

namespace Narayana.Word

private theorem h17 : slab 68 1 17 = true := by decide +kernel

private theorem h25 : slab 68 1 25 = true :=
  slab_join (r := 17) (s := 8) h17 (by decide +kernel)

private theorem h31 : slab 68 1 31 = true :=
  slab_join (r := 25) (s := 6) h25 (by decide +kernel)

private theorem h36 : slab 68 1 36 = true :=
  slab_join (r := 31) (s := 5) h31 (by decide +kernel)

private theorem h40 : slab 68 1 40 = true :=
  slab_join (r := 36) (s := 4) h36 (by decide +kernel)

private theorem h43 : slab 68 1 43 = true :=
  slab_join (r := 40) (s := 3) h40 (by decide +kernel)

private theorem h46 : slab 68 1 46 = true :=
  slab_join (r := 43) (s := 3) h43 (by decide +kernel)

private theorem h48 : slab 68 1 48 = true :=
  slab_join (r := 46) (s := 2) h46 (by decide +kernel)

private theorem h50 : slab 68 1 50 = true :=
  slab_join (r := 48) (s := 2) h48 (by decide +kernel)

private theorem h52 : slab 68 1 52 = true :=
  slab_join (r := 50) (s := 2) h50 (by decide +kernel)

private theorem h54 : slab 68 1 54 = true :=
  slab_join (r := 52) (s := 2) h52 (by decide +kernel)

private theorem h56 : slab 68 1 56 = true :=
  slab_join (r := 54) (s := 2) h54 (by decide +kernel)

private theorem h57 : slab 68 1 57 = true :=
  slab_join (r := 56) (s := 1) h56 (by decide +kernel)

private theorem h58 : slab 68 1 58 = true :=
  slab_join (r := 57) (s := 1) h57 (by decide +kernel)

private theorem h59 : slab 68 1 59 = true :=
  slab_join (r := 58) (s := 1) h58 (by decide +kernel)

private theorem h60 : slab 68 1 60 = true :=
  slab_join (r := 59) (s := 1) h59 (by decide +kernel)

private theorem h61 : slab 68 1 61 = true :=
  slab_join (r := 60) (s := 1) h60 (by decide +kernel)

private theorem h62 : slab 68 1 62 = true :=
  slab_join (r := 61) (s := 1) h61 (by decide +kernel)

private theorem h63 : slab 68 1 63 = true :=
  slab_join (r := 62) (s := 1) h62 (by decide +kernel)

private theorem h64 : slab 68 1 64 = true :=
  slab_join (r := 63) (s := 1) h63 (by decide +kernel)

private theorem h65 : slab 68 1 65 = true :=
  slab_join (r := 64) (s := 1) h64 (by decide +kernel)

private theorem h66 : slab 68 1 66 = true :=
  slab_join (r := 65) (s := 1) h65 (by decide +kernel)

private theorem h67 : slab 68 1 67 = true :=
  slab_join (r := 66) (s := 1) h66 (by decide +kernel)

theorem checked68 : series 68 1 = true := series_one h67

end Narayana.Word
