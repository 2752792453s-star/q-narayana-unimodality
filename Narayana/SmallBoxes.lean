module

public import Narayana.Digits
public import Narayana.ArrayProof
public import Narayana.Product

@[expose] public section

/-! Kernel-only verification of the 8 × 8 grid of starting rectangles. -/
namespace Narayana
open Check Digits

def smallStrong (a b : ℕ) : Bool :=
  every (fun i => decide (gCoeff a b (i+1) < gCoeff a b (i+2))) (a*b/2-1)

theorem smallStrong_ok {a b : ℕ} (h : smallStrong a b = true) :
    Strong (G a b) (a*b) := by
  rintro (_|(_|i)) h₂ hmax <;> try omega
  have hd := (every_iff _ _).mp h i (by omega)
  rw [delta_succ,sub_pos,← gCoeff_eq,← gCoeff_eq,Int.ofNat_lt]
  exact of_decide_eq_true hd

def boxes : Bool :=
  every (fun a => every (fun b => smallStrong (a+8) (b+8)) 8) 8

theorem boxes_ok (h : boxes = true) {a b : ℕ}
    (ha : 8 ≤ a) (ha' : a < 16) (hb : 8 ≤ b) (hb' : b < 16) :
    Strong (G a b) (a*b) := by
  have row := (every_iff _ _).mp h (a-8) (by omega)
  have cell := (every_iff _ _).mp row (b-8) (by omega)
  rw [Nat.sub_add_cancel ha,Nat.sub_add_cancel hb] at cell
  exact smallStrong_ok cell

theorem boxes_true : boxes = true := by decide +kernel

end Narayana
