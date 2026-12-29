module

public import Narayana.WordChunks
import Narayana.Words.R059

@[expose] public section

/-! Kernel evaluation for m = 60, 1 ≤ b ≤ a ≤ 63. -/
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 200000

namespace Narayana.Word

private theorem h21 : slab 60 1 21 = true := by decide +kernel

private theorem h30 : slab 60 1 30 = true :=
  slab_join (r := 21) (s := 9) h21 (by decide +kernel)

private theorem h36 : slab 60 1 36 = true :=
  slab_join (r := 30) (s := 6) h30 (by decide +kernel)

private theorem h41 : slab 60 1 41 = true :=
  slab_join (r := 36) (s := 5) h36 (by decide +kernel)

private theorem h45 : slab 60 1 45 = true :=
  slab_join (r := 41) (s := 4) h41 (by decide +kernel)

private theorem h48 : slab 60 1 48 = true :=
  slab_join (r := 45) (s := 3) h45 (by decide +kernel)

private theorem h51 : slab 60 1 51 = true :=
  slab_join (r := 48) (s := 3) h48 (by decide +kernel)

private theorem h53 : slab 60 1 53 = true :=
  slab_join (r := 51) (s := 2) h51 (by decide +kernel)

private theorem h55 : slab 60 1 55 = true :=
  slab_join (r := 53) (s := 2) h53 (by decide +kernel)

private theorem h57 : slab 60 1 57 = true :=
  slab_join (r := 55) (s := 2) h55 (by decide +kernel)

private theorem h59 : slab 60 1 59 = true :=
  slab_join (r := 57) (s := 2) h57 (by decide +kernel)

private theorem h61 : slab 60 1 61 = true :=
  slab_join (r := 59) (s := 2) h59 (by decide +kernel)

private theorem h62 : slab 60 1 62 = true :=
  slab_join (r := 61) (s := 1) h61 (by decide +kernel)

private theorem h63 : slab 60 1 63 = true :=
  slab_join (r := 62) (s := 1) h62 (by decide +kernel)

theorem checked60 : series 60 1 = true := series_one h63

end Narayana.Word
