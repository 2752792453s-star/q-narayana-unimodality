module

public import Narayana.WordChunks
import Narayana.Words.R047

@[expose] public section

/-! Kernel evaluation for m = 48, 1 ≤ b ≤ a ≤ 63. -/
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 200000

namespace Narayana.Word

private theorem h29 : slab 48 1 29 = true := by decide +kernel

private theorem h39 : slab 48 1 39 = true :=
  slab_join (r := 29) (s := 10) h29 (by decide +kernel)

private theorem h45 : slab 48 1 45 = true :=
  slab_join (r := 39) (s := 6) h39 (by decide +kernel)

private theorem h50 : slab 48 1 50 = true :=
  slab_join (r := 45) (s := 5) h45 (by decide +kernel)

private theorem h54 : slab 48 1 54 = true :=
  slab_join (r := 50) (s := 4) h50 (by decide +kernel)

private theorem h57 : slab 48 1 57 = true :=
  slab_join (r := 54) (s := 3) h54 (by decide +kernel)

private theorem h59 : slab 48 1 59 = true :=
  slab_join (r := 57) (s := 2) h57 (by decide +kernel)

private theorem h61 : slab 48 1 61 = true :=
  slab_join (r := 59) (s := 2) h59 (by decide +kernel)

private theorem h63 : slab 48 1 63 = true :=
  slab_join (r := 61) (s := 2) h61 (by decide +kernel)

theorem checked48 : series 48 1 = true := series_one h63

end Narayana.Word
