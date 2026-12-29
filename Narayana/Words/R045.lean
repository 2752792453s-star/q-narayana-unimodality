module

public import Narayana.WordChunks
import Narayana.Words.R044

@[expose] public section

/-! Kernel evaluation for m = 45, 1 ≤ b ≤ a ≤ 63. -/
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 200000

namespace Narayana.Word

private theorem h31 : slab 45 1 31 = true := by decide +kernel

private theorem h41 : slab 45 1 41 = true :=
  slab_join (r := 31) (s := 10) h31 (by decide +kernel)

private theorem h47 : slab 45 1 47 = true :=
  slab_join (r := 41) (s := 6) h41 (by decide +kernel)

private theorem h52 : slab 45 1 52 = true :=
  slab_join (r := 47) (s := 5) h47 (by decide +kernel)

private theorem h55 : slab 45 1 55 = true :=
  slab_join (r := 52) (s := 3) h52 (by decide +kernel)

private theorem h58 : slab 45 1 58 = true :=
  slab_join (r := 55) (s := 3) h55 (by decide +kernel)

private theorem h61 : slab 45 1 61 = true :=
  slab_join (r := 58) (s := 3) h58 (by decide +kernel)

private theorem h63 : slab 45 1 63 = true :=
  slab_join (r := 61) (s := 2) h61 (by decide +kernel)

theorem checked45 : series 45 1 = true := series_one h63

end Narayana.Word
