module

public import Narayana.WordChunks
import Narayana.Words.R057

@[expose] public section

/-! Kernel evaluation for m = 58, 1 ≤ b ≤ a ≤ 63. -/
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 200000

namespace Narayana.Word

private theorem h22 : slab 58 1 22 = true := by decide +kernel

private theorem h32 : slab 58 1 32 = true :=
  slab_join (r := 22) (s := 10) h22 (by decide +kernel)

private theorem h38 : slab 58 1 38 = true :=
  slab_join (r := 32) (s := 6) h32 (by decide +kernel)

private theorem h43 : slab 58 1 43 = true :=
  slab_join (r := 38) (s := 5) h38 (by decide +kernel)

private theorem h47 : slab 58 1 47 = true :=
  slab_join (r := 43) (s := 4) h43 (by decide +kernel)

private theorem h50 : slab 58 1 50 = true :=
  slab_join (r := 47) (s := 3) h47 (by decide +kernel)

private theorem h53 : slab 58 1 53 = true :=
  slab_join (r := 50) (s := 3) h50 (by decide +kernel)

private theorem h55 : slab 58 1 55 = true :=
  slab_join (r := 53) (s := 2) h53 (by decide +kernel)

private theorem h57 : slab 58 1 57 = true :=
  slab_join (r := 55) (s := 2) h55 (by decide +kernel)

private theorem h59 : slab 58 1 59 = true :=
  slab_join (r := 57) (s := 2) h57 (by decide +kernel)

private theorem h61 : slab 58 1 61 = true :=
  slab_join (r := 59) (s := 2) h59 (by decide +kernel)

private theorem h62 : slab 58 1 62 = true :=
  slab_join (r := 61) (s := 1) h61 (by decide +kernel)

private theorem h63 : slab 58 1 63 = true :=
  slab_join (r := 62) (s := 1) h62 (by decide +kernel)

theorem checked58 : series 58 1 = true := series_one h63

end Narayana.Word
