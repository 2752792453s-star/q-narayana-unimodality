module

public import Narayana.WordChunks

@[expose] public section

-- Two import chains bound the number of large reductions running at once.
/-! Kernel evaluation for m = 107, 1 ≤ b ≤ a ≤ 106. -/
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 200000

namespace Narayana.Word

private theorem h5 : slab 107 1 5 = true := by decide +kernel

private theorem h9 : slab 107 1 9 = true :=
  slab_join (r := 5) (s := 4) h5 (by decide +kernel)

private theorem h12 : slab 107 1 12 = true :=
  slab_join (r := 9) (s := 3) h9 (by decide +kernel)

private theorem h15 : slab 107 1 15 = true :=
  slab_join (r := 12) (s := 3) h12 (by decide +kernel)

private theorem h17 : slab 107 1 17 = true :=
  slab_join (r := 15) (s := 2) h15 (by decide +kernel)

private theorem h19 : slab 107 1 19 = true :=
  slab_join (r := 17) (s := 2) h17 (by decide +kernel)

private theorem h21 : slab 107 1 21 = true :=
  slab_join (r := 19) (s := 2) h19 (by decide +kernel)

private theorem h23 : slab 107 1 23 = true :=
  slab_join (r := 21) (s := 2) h21 (by decide +kernel)

private theorem h25 : slab 107 1 25 = true :=
  slab_join (r := 23) (s := 2) h23 (by decide +kernel)

private theorem h26 : slab 107 1 26 = true :=
  slab_join (r := 25) (s := 1) h25 (by decide +kernel)

private theorem h27 : slab 107 1 27 = true :=
  slab_join (r := 26) (s := 1) h26 (by decide +kernel)

private theorem h28 : slab 107 1 28 = true :=
  slab_join (r := 27) (s := 1) h27 (by decide +kernel)

private theorem h29 : slab 107 1 29 = true :=
  slab_join (r := 28) (s := 1) h28 (by decide +kernel)

private theorem h30 : slab 107 1 30 = true :=
  slab_join (r := 29) (s := 1) h29 (by decide +kernel)

private theorem h31 : slab 107 1 31 = true :=
  slab_join (r := 30) (s := 1) h30 (by decide +kernel)

private theorem h32 : slab 107 1 32 = true :=
  slab_join (r := 31) (s := 1) h31 (by decide +kernel)

private theorem h33 : slab 107 1 33 = true :=
  slab_join (r := 32) (s := 1) h32 (by decide +kernel)

private theorem h34 : slab 107 1 34 = true :=
  slab_join (r := 33) (s := 1) h33 (by decide +kernel)

private theorem h35 : slab 107 1 35 = true :=
  slab_join (r := 34) (s := 1) h34 (by decide +kernel)

private theorem h36 : slab 107 1 36 = true :=
  slab_join (r := 35) (s := 1) h35 (by decide +kernel)

private theorem h37 : slab 107 1 37 = true :=
  slab_join (r := 36) (s := 1) h36 (by decide +kernel)

private theorem h38 : slab 107 1 38 = true :=
  slab_join (r := 37) (s := 1) h37 (by decide +kernel)

private theorem h39 : slab 107 1 39 = true :=
  slab_join (r := 38) (s := 1) h38 (by decide +kernel)

private theorem h40 : slab 107 1 40 = true :=
  slab_join (r := 39) (s := 1) h39 (by decide +kernel)

private theorem h41 : slab 107 1 41 = true :=
  slab_join (r := 40) (s := 1) h40 (by decide +kernel)

private theorem h42 : slab 107 1 42 = true :=
  slab_join (r := 41) (s := 1) h41 (by decide +kernel)

private theorem h43 : slab 107 1 43 = true :=
  slab_join (r := 42) (s := 1) h42 (by decide +kernel)

private theorem h44 : slab 107 1 44 = true :=
  slab_join (r := 43) (s := 1) h43 (by decide +kernel)

private theorem h45 : slab 107 1 45 = true :=
  slab_join (r := 44) (s := 1) h44 (by decide +kernel)

private theorem h46 : slab 107 1 46 = true :=
  slab_join (r := 45) (s := 1) h45 (by decide +kernel)

private theorem h47 : slab 107 1 47 = true :=
  slab_join (r := 46) (s := 1) h46 (by decide +kernel)

private theorem h48 : slab 107 1 48 = true :=
  slab_join (r := 47) (s := 1) h47 (by decide +kernel)

private theorem h49 : slab 107 1 49 = true :=
  slab_join (r := 48) (s := 1) h48 (by decide +kernel)

private theorem h50 : slab 107 1 50 = true :=
  slab_join (r := 49) (s := 1) h49 (by decide +kernel)

private theorem h51 : slab 107 1 51 = true :=
  slab_join (r := 50) (s := 1) h50 (by decide +kernel)

private theorem h52 : slab 107 1 52 = true :=
  slab_join (r := 51) (s := 1) h51 (by decide +kernel)

private theorem h53 : slab 107 1 53 = true :=
  slab_join (r := 52) (s := 1) h52 (by decide +kernel)

private theorem h54 : slab 107 1 54 = true :=
  slab_join (r := 53) (s := 1) h53 (by decide +kernel)

private theorem h55 : slab 107 1 55 = true :=
  slab_join (r := 54) (s := 1) h54 (by decide +kernel)

private theorem h56 : slab 107 1 56 = true :=
  slab_join (r := 55) (s := 1) h55 (by decide +kernel)

private theorem h57 : slab 107 1 57 = true :=
  slab_join (r := 56) (s := 1) h56 (by decide +kernel)

private theorem h58 : slab 107 1 58 = true :=
  slab_join (r := 57) (s := 1) h57 (by decide +kernel)

private theorem h59 : slab 107 1 59 = true :=
  slab_join (r := 58) (s := 1) h58 (by decide +kernel)

private theorem h60 : slab 107 1 60 = true :=
  slab_join (r := 59) (s := 1) h59 (by decide +kernel)

private theorem h61 : slab 107 1 61 = true :=
  slab_join (r := 60) (s := 1) h60 (by decide +kernel)

private theorem h62 : slab 107 1 62 = true :=
  slab_join (r := 61) (s := 1) h61 (by decide +kernel)

private theorem h63 : slab 107 1 63 = true :=
  slab_join (r := 62) (s := 1) h62 (by decide +kernel)

private theorem h64 : slab 107 1 64 = true :=
  slab_join (r := 63) (s := 1) h63 (by decide +kernel)

private theorem h65 : slab 107 1 65 = true :=
  slab_join (r := 64) (s := 1) h64 (by decide +kernel)

private theorem h66 : slab 107 1 66 = true :=
  slab_join (r := 65) (s := 1) h65 (by decide +kernel)

private theorem h67 : slab 107 1 67 = true :=
  slab_join (r := 66) (s := 1) h66 (by decide +kernel)

private theorem h68 : slab 107 1 68 = true :=
  slab_join (r := 67) (s := 1) h67 (by decide +kernel)

private theorem h69 : slab 107 1 69 = true :=
  slab_join (r := 68) (s := 1) h68 (by decide +kernel)

private theorem h70 : slab 107 1 70 = true :=
  slab_join (r := 69) (s := 1) h69 (by decide +kernel)

private theorem h71 : slab 107 1 71 = true :=
  slab_join (r := 70) (s := 1) h70 (by decide +kernel)

private theorem h72 : slab 107 1 72 = true :=
  slab_join (r := 71) (s := 1) h71 (by decide +kernel)

private theorem h73 : slab 107 1 73 = true :=
  slab_join (r := 72) (s := 1) h72 (by decide +kernel)

private theorem h74 : slab 107 1 74 = true :=
  slab_join (r := 73) (s := 1) h73 (by decide +kernel)

private theorem h75 : slab 107 1 75 = true :=
  slab_join (r := 74) (s := 1) h74 (by decide +kernel)

private theorem h76 : slab 107 1 76 = true :=
  slab_join (r := 75) (s := 1) h75 (by decide +kernel)

private theorem h77 : slab 107 1 77 = true :=
  slab_join (r := 76) (s := 1) h76 (by decide +kernel)

private theorem h78 : slab 107 1 78 = true :=
  slab_join (r := 77) (s := 1) h77 (by decide +kernel)

private theorem h79 : slab 107 1 79 = true :=
  slab_join (r := 78) (s := 1) h78 (by decide +kernel)

private theorem h80 : slab 107 1 80 = true :=
  slab_join (r := 79) (s := 1) h79 (by decide +kernel)

private theorem h81 : slab 107 1 81 = true :=
  slab_join (r := 80) (s := 1) h80 (by decide +kernel)

private theorem h82 : slab 107 1 82 = true :=
  slab_join (r := 81) (s := 1) h81 (by decide +kernel)

private theorem h83 : slab 107 1 83 = true :=
  slab_join (r := 82) (s := 1) h82 (by decide +kernel)

private theorem h84 : slab 107 1 84 = true :=
  slab_join (r := 83) (s := 1) h83 (by decide +kernel)

private theorem h85 : slab 107 1 85 = true :=
  slab_join (r := 84) (s := 1) h84 (by decide +kernel)

private theorem h86 : slab 107 1 86 = true :=
  slab_join (r := 85) (s := 1) h85 (by decide +kernel)

private theorem h87 : slab 107 1 87 = true :=
  slab_join (r := 86) (s := 1) h86 (by decide +kernel)

private theorem h88 : slab 107 1 88 = true :=
  slab_join (r := 87) (s := 1) h87 (by decide +kernel)

private theorem h89 : slab 107 1 89 = true :=
  slab_join (r := 88) (s := 1) h88 (by decide +kernel)

private theorem h90 : slab 107 1 90 = true :=
  slab_join (r := 89) (s := 1) h89 (by decide +kernel)

private theorem h91 : slab 107 1 91 = true :=
  slab_join (r := 90) (s := 1) h90 (by decide +kernel)

private theorem h92 : slab 107 1 92 = true :=
  slab_join (r := 91) (s := 1) h91 (by decide +kernel)

private theorem h93 : slab 107 1 93 = true :=
  slab_join (r := 92) (s := 1) h92 (by decide +kernel)

private theorem h94 : slab 107 1 94 = true :=
  slab_join (r := 93) (s := 1) h93 (by decide +kernel)

private theorem h95 : slab 107 1 95 = true :=
  slab_join (r := 94) (s := 1) h94 (by decide +kernel)

private theorem h96 : slab 107 1 96 = true :=
  slab_join (r := 95) (s := 1) h95 (by decide +kernel)

private theorem h97 : slab 107 1 97 = true :=
  slab_join (r := 96) (s := 1) h96 (by decide +kernel)

private theorem h98 : slab 107 1 98 = true :=
  slab_join (r := 97) (s := 1) h97 (by decide +kernel)

private theorem h99 : slab 107 1 99 = true :=
  slab_join (r := 98) (s := 1) h98 (by decide +kernel)

private theorem h100 : slab 107 1 100 = true :=
  slab_join (r := 99) (s := 1) h99 (by decide +kernel)

private theorem h101 : slab 107 1 101 = true :=
  slab_join (r := 100) (s := 1) h100 (by decide +kernel)

private theorem h102 : slab 107 1 102 = true :=
  slab_join (r := 101) (s := 1) h101 (by decide +kernel)

private theorem h103 : slab 107 1 103 = true :=
  slab_join (r := 102) (s := 1) h102 (by decide +kernel)

private theorem h104 : slab 107 1 104 = true :=
  slab_join (r := 103) (s := 1) h103 (by decide +kernel)

private theorem h105 : slab 107 1 105 = true :=
  slab_join (r := 104) (s := 1) h104 (by decide +kernel)

private theorem h106 : slab 107 1 106 = true :=
  slab_join (r := 105) (s := 1) h105 (by decide +kernel)

theorem checked107 : series 107 1 = true := series_one h106

end Narayana.Word
