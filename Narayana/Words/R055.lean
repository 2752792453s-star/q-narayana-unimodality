module

public import Narayana.WordChunks
import Narayana.Words.R054

@[expose] public section

/-! Kernel evaluation for m = 55, 1 ≤ b ≤ a ≤ 63. -/
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 200000

namespace Narayana.Word

private theorem h24 : slab 55 1 24 = true := by decide +kernel

private theorem h34 : slab 55 1 34 = true :=
  slab_join (r := 24) (s := 10) h24 (by decide +kernel)

private theorem h40 : slab 55 1 40 = true :=
  slab_join (r := 34) (s := 6) h34 (by decide +kernel)

private theorem h45 : slab 55 1 45 = true :=
  slab_join (r := 40) (s := 5) h40 (by decide +kernel)

private theorem h49 : slab 55 1 49 = true :=
  slab_join (r := 45) (s := 4) h45 (by decide +kernel)

private theorem h52 : slab 55 1 52 = true :=
  slab_join (r := 49) (s := 3) h49 (by decide +kernel)

private theorem h55 : slab 55 1 55 = true :=
  slab_join (r := 52) (s := 3) h52 (by decide +kernel)

private theorem h57 : slab 55 1 57 = true :=
  slab_join (r := 55) (s := 2) h55 (by decide +kernel)

private theorem h59 : slab 55 1 59 = true :=
  slab_join (r := 57) (s := 2) h57 (by decide +kernel)

private theorem h61 : slab 55 1 61 = true :=
  slab_join (r := 59) (s := 2) h59 (by decide +kernel)

private theorem h63 : slab 55 1 63 = true :=
  slab_join (r := 61) (s := 2) h61 (by decide +kernel)

theorem checked55 : series 55 1 = true := series_one h63

end Narayana.Word
