module

public import Narayana.WordChunks
import Narayana.Words.R062

@[expose] public section

/-! Kernel evaluation for m = 63, 1 ≤ b ≤ a ≤ 63. -/
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 200000

namespace Narayana.Word

private theorem h19 : slab 63 1 19 = true := by decide +kernel

private theorem h28 : slab 63 1 28 = true :=
  slab_join (r := 19) (s := 9) h19 (by decide +kernel)

private theorem h34 : slab 63 1 34 = true :=
  slab_join (r := 28) (s := 6) h28 (by decide +kernel)

private theorem h39 : slab 63 1 39 = true :=
  slab_join (r := 34) (s := 5) h34 (by decide +kernel)

private theorem h43 : slab 63 1 43 = true :=
  slab_join (r := 39) (s := 4) h39 (by decide +kernel)

private theorem h46 : slab 63 1 46 = true :=
  slab_join (r := 43) (s := 3) h43 (by decide +kernel)

private theorem h49 : slab 63 1 49 = true :=
  slab_join (r := 46) (s := 3) h46 (by decide +kernel)

private theorem h51 : slab 63 1 51 = true :=
  slab_join (r := 49) (s := 2) h49 (by decide +kernel)

private theorem h53 : slab 63 1 53 = true :=
  slab_join (r := 51) (s := 2) h51 (by decide +kernel)

private theorem h55 : slab 63 1 55 = true :=
  slab_join (r := 53) (s := 2) h53 (by decide +kernel)

private theorem h57 : slab 63 1 57 = true :=
  slab_join (r := 55) (s := 2) h55 (by decide +kernel)

private theorem h59 : slab 63 1 59 = true :=
  slab_join (r := 57) (s := 2) h57 (by decide +kernel)

private theorem h60 : slab 63 1 60 = true :=
  slab_join (r := 59) (s := 1) h59 (by decide +kernel)

private theorem h61 : slab 63 1 61 = true :=
  slab_join (r := 60) (s := 1) h60 (by decide +kernel)

private theorem h62 : slab 63 1 62 = true :=
  slab_join (r := 61) (s := 1) h61 (by decide +kernel)

private theorem h63 : slab 63 1 63 = true :=
  slab_join (r := 62) (s := 1) h62 (by decide +kernel)

theorem checked63 : series 63 1 = true := series_one h63

end Narayana.Word
