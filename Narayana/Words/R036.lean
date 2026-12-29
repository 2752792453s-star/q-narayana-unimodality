module

public import Narayana.WordChunks
import Narayana.Words.R035

@[expose] public section

/-! Kernel evaluation for m = 36, 1 ≤ b ≤ a ≤ 63. -/
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 200000

namespace Narayana.Word

private theorem h37 : slab 36 1 37 = true := by decide +kernel

private theorem h47 : slab 36 1 47 = true :=
  slab_join (r := 37) (s := 10) h37 (by decide +kernel)

private theorem h53 : slab 36 1 53 = true :=
  slab_join (r := 47) (s := 6) h47 (by decide +kernel)

private theorem h57 : slab 36 1 57 = true :=
  slab_join (r := 53) (s := 4) h53 (by decide +kernel)

private theorem h60 : slab 36 1 60 = true :=
  slab_join (r := 57) (s := 3) h57 (by decide +kernel)

private theorem h63 : slab 36 1 63 = true :=
  slab_join (r := 60) (s := 3) h60 (by decide +kernel)

theorem checked36 : series 36 1 = true := series_one h63

end Narayana.Word
