module

public import Narayana.ScaleIntegral

@[expose] public section

noncomputable section
namespace Narayana.Wing
open Finset Real MeasureTheory Arc
open scoped Topology

/-! A uniform lower envelope for the real part in the rescaled
variable x = t√W. It is integrated exactly as a polynomial. -/

variable {m a b : ℕ} {u M W t c w γ x d : ℝ}

def lower7 (x : ℝ) := 1-x+x^2/2-x^3/6+x^4/24-x^5/120+x^6/720-x^7/5040

theorem lower7_ok (hx : 0 ≤ x) : lower7 x ≤ Real.exp (-x) := by
  have hh : Real.exp x * lower7 x ≤ Real.exp 0 * lower7 0 := by
    apply decreasing (f:=fun s => Real.exp s * lower7 s) hx
    intro s hs
    have hd := hasDerivAt_id' s
    have h₀ := (hasDerivAt_const s (1:ℝ)).fun_sub hd
    have h₁ := h₀.fun_add ((hd.fun_pow 2).div_const 2)
    have h₂ := h₁.fun_sub ((hd.fun_pow 3).div_const 6)
    have h₃ := h₂.fun_add ((hd.fun_pow 4).div_const 24)
    have h₄ := h₃.fun_sub ((hd.fun_pow 5).div_const 120)
    have h₅ := h₄.fun_add ((hd.fun_pow 6).div_const 720)
    have h₆ := h₅.fun_sub ((hd.fun_pow 7).div_const 5040)
    refine ⟨_,(Real.hasDerivAt_exp s).mul h₆,?_⟩
    norm_num [lower7]
    have := hs.1
    linarith [show 0 ≤ Real.exp s*s^7 by positivity]
  apply le_of_mul_le_mul_left _ (Real.exp_pos x)
  rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
  simpa [lower7] using hh

def peak (w γ x : ℝ) := lower7 (γ*x^2) + weight x w - 1

def peakIntegral (w γ x : ℝ) :=
  0.999*x - γ*x^3/3 + (γ^2/2)*x^5/5 - (γ^3/6)*x^7/7 +
  (γ^4/24)*x^9/9 - (γ^5/120)*x^11/11 + (γ^6/720)*x^13/13 - (γ^7/5040)*x^15/15 -
  (1/(18*w))*x^7/7 - (1.01/(3*w))*x^5/5

theorem peak_deriv (w γ x : ℝ) :
    HasDerivAt (peakIntegral w γ) (peak w γ x) x := by
  have hd := hasDerivAt_id' x
  have term (a : ℝ) (n : ℕ) := ((hd.fun_pow n).const_mul a).div_const (n:ℝ)
  have h₀ := hd.const_mul (0.999:ℝ)
  have h₁ := h₀.fun_sub (term γ 3)
  have h₂ := h₁.fun_add (term (γ^2/2) 5)
  have h₃ := h₂.fun_sub (term (γ^3/6) 7)
  have h₄ := h₃.fun_add (term (γ^4/24) 9)
  have h₅ := h₄.fun_sub (term (γ^5/120) 11)
  have h₆ := h₅.fun_add (term (γ^6/720) 13)
  have h₇ := h₆.fun_sub (term (γ^7/5040) 15)
  have h₈ := h₇.fun_sub (term (1/(18*w)) 7)
  convert! h₈.fun_sub (term (1.01/(3*w)) 5) using 1
  norm_num [peak,lower7,weight]
  ring

end Narayana.Wing
