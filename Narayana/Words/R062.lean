module

public import Narayana.WordChunks
import Narayana.Words.R061

@[expose] public section

/-! Kernel evaluation for m = 62, 1 ≤ b ≤ a ≤ 63. -/
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 200000

namespace Narayana.Word

private theorem h20 : slab 62 1 20 = true := by decide +kernel

private theorem h29 : slab 62 1 29 = true :=
  slab_join (r := 20) (s := 9) h20 (by decide +kernel)

private theorem h35 : slab 62 1 35 = true :=
  slab_join (r := 29) (s := 6) h29 (by decide +kernel)

private theorem h40 : slab 62 1 40 = true :=
  slab_join (r := 35) (s := 5) h35 (by decide +kernel)

private theorem h44 : slab 62 1 44 = true :=
  slab_join (r := 40) (s := 4) h40 (by decide +kernel)

private theorem h47 : slab 62 1 47 = true :=
  slab_join (r := 44) (s := 3) h44 (by decide +kernel)

private theorem h50 : slab 62 1 50 = true :=
  slab_join (r := 47) (s := 3) h47 (by decide +kernel)

private theorem h52 : slab 62 1 52 = true :=
  slab_join (r := 50) (s := 2) h50 (by decide +kernel)

private theorem h54 : slab 62 1 54 = true :=
  slab_join (r := 52) (s := 2) h52 (by decide +kernel)

private theorem h56 : slab 62 1 56 = true :=
  slab_join (r := 54) (s := 2) h54 (by decide +kernel)

private theorem h58 : slab 62 1 58 = true :=
  slab_join (r := 56) (s := 2) h56 (by decide +kernel)

private theorem h60 : slab 62 1 60 = true :=
  slab_join (r := 58) (s := 2) h58 (by decide +kernel)

private theorem h61 : slab 62 1 61 = true :=
  slab_join (r := 60) (s := 1) h60 (by decide +kernel)

private theorem h62 : slab 62 1 62 = true :=
  slab_join (r := 61) (s := 1) h61 (by decide +kernel)

private theorem h63 : slab 62 1 63 = true :=
  slab_join (r := 62) (s := 1) h62 (by decide +kernel)

theorem checked62 : series 62 1 = true := series_one h63

end Narayana.Word
