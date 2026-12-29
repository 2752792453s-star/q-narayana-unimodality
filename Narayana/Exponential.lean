module

public import Narayana.Contour
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

noncomputable section
namespace Narayana.Arc
open Finset Real MeasureTheory
open scoped Topology

/-!
Reusable certificates for decimal bounds. Evaluating these lemmas uses
only rational arithmetic in the kernel, including for negative arguments.
-/

def taylor (x : ℝ) := 1+x+x^2/2+x^3/6+x^4/24+x^5/120+x^6/720+
    x^7/5040+x^8/40320+x^9/362880

theorem taylor_ok {x : ℝ} (h : |x| ≤ 1) :
    taylor x - x^10/3000000 ≤ Real.exp x ∧ Real.exp x ≤ taylor x + x^10/3000000 := by
  have hh := Real.exp_bound h (n:=10) (by decide)
  rw [Even.pow_abs (show Even 10 by decide),abs_le] at hh
  norm_num [Finset.sum_range_succ,Nat.factorial] at hh
  unfold taylor
  constructor <;> linarith [show 0 ≤ x^10 by positivity]

theorem exp_lo {x r : ℝ} (n : ℕ) (hn : 0 < n)
    (hx : |x/n| ≤ 1) (h0 : 0 ≤ taylor (x/n)-(x/n)^10/3000000)
    (h : r ≤ (taylor (x/n)-(x/n)^10/3000000)^n) : r ≤ Real.exp x := by
  have hr := pow_le_pow_left₀ h0 (taylor_ok hx).1 n
  rw [← Real.exp_natCast_mul,mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)] at hr
  exact h.trans hr

theorem exp_hi {x r : ℝ} (n : ℕ) (hn : 0 < n)
    (hx : |x/n| ≤ 1) (h : (taylor (x/n)+(x/n)^10/3000000)^n ≤ r) : Real.exp x ≤ r := by
  have hr := pow_le_pow_left₀ (Real.exp_pos _).le (taylor_ok hx).2 n
  rw [← Real.exp_natCast_mul,mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)] at hr
  exact hr.trans h

theorem central_const : 0.59 ≤ 0.99 * Real.exp (-0.51) := by
  have h : 0.60 ≤ Real.exp (-0.51) := by apply exp_lo 1 <;> norm_num [taylor]
  linarith

theorem exp_edge : Real.exp (-0.24*40) ≤ 0.000068 := by
  apply exp_hi 10 <;> norm_num [taylor]

end Narayana.Arc
