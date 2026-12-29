module

public import Narayana.SmallCheck
public import Lean.Elab.Term

@[expose] public section

/-!
The elaborator proposes a natural-number literal only. Kernel reduction
checks all 1765 digits and the signed product identity independently.
-/
namespace Narayana.Start
open Finset Polynomial Check

namespace Short
private meta def guess (n : ℕ) : ℕ := Id.run do
  let L := 1 <<< (320*n)
  let mask := L-1
  let mut z := 1
  for j in [2:109] do
    let mut s := j
    for _ in [0:12] do
      if n ≤ s then break
      z := (z + (z <<< (320*s))) &&& mask
      s := s * 2
  for j in [110:n] do
    for _ in [0:2] do
      z := (z + L - ((z <<< (320*j)) &&& mask)) &&& mask
  return z

section
local elab "shortWitness" : term => return Lean.mkRawNatLit (guess 1765)

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

private def proposal : ℕ := shortWitness

private theorem positive_digits : every (good proposal) 1765 = true := by decide +kernel

private theorem product_identity :
    sweep (baseNum^1765) 2 proposal 107 =
      squared (baseNum^1765) (sweep (baseNum^1765) 110 1 1655) := by decide +kernel

theorem checked_product :
    ∃ H : Poly, EqTo 1765 ((∏ j ∈ Icc 2 108, d j) * H).coeff
      ((∏ j ∈ Icc 110 1764, (d j)^2) : Poly).coeff ∧
    NN 1765 H ∧ (∀ k, k < 1765 → k ≠ 1 → 0 < H.coeff k) ∧ H.coeff 1 = 0 := by
  obtain ⟨_,hn,hp,hz⟩ := unpack_checked positive_digits
  exact ⟨unpack 1765 proposal,compare positive_digits product_identity,hn,hp,hz (by decide)⟩

end
end Short

theorem small_product :
    ∃ H : Poly, EqTo 1765 ((∏ j ∈ Icc 2 108, d j) * H).coeff
      ((∏ j ∈ Icc 110 1764, (d j)^2) : Poly).coeff ∧
    NN 1765 H ∧ (∀ k, k < 1765 → k ≠ 1 → 0 < H.coeff k) := by
  obtain ⟨H,he,hn,hp,_⟩ := Short.checked_product
  exact ⟨H,he,hn,hp⟩

end Narayana.Start
