module

public import Narayana.SmallArguments

@[expose] public section

noncomputable section
namespace Narayana.Arc
open Finset Real MeasureTheory
open scoped Topology

/-! Monotonicity of sinc and of exp(x²/6) sinc(x) on (0,π].
Two derivative tests take the place of a second Euler product. -/

theorem xcos_le_sin {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ π) : x*cos x ≤ sin x := by
  let f := fun r : ℝ => sin r - r*cos r
  have hh : f 0 ≤ f x := by
    apply increasing hx
    intro r hr
    have hp := mul_nonneg hr.1 (Real.sin_nonneg_of_nonneg_of_le_pi hr.1 (hr.2.trans hx'))
    exact ⟨_,(Real.hasDerivAt_sin r).sub ((hasDerivAt_id' r).fun_mul (Real.hasDerivAt_cos r)),
      by linarith⟩
  simpa [f,sub_nonneg] using hh

theorem sin_scale {x y : ℝ} (hx : 0 < x) (hy : x ≤ y) (hy' : y ≤ π) :
    x*sin y ≤ y*sin x := by
  have h : sin y/y ≤ sin x/x := by
    apply decreasing (f:=fun r => sin r/r) hy
    intro r hr
    have hr' := hx.trans_le hr.1
    exact ⟨_,(Real.hasDerivAt_sin r).div (hasDerivAt_id' r) hr'.ne',
      div_nonpos_of_nonpos_of_nonneg (by linarith [xcos_le_sin hr'.le (hr.2.trans hy')]) (sq_nonneg _)⟩
  rw [div_le_div_iff₀ (hx.trans_le hy) hx] at h
  linarith

theorem xcos_strong {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ π) :
    x*cos x - sin x + x^2/3*sin x ≤ 0 := by
  let f := fun r : ℝ => r*cos r - sin r + r^2/3*sin r
  have hh : f x ≤ f 0 := by
    apply decreasing hx
    intro r hr
    have h := mul_le_mul_of_nonneg_left (xcos_le_sin hr.1 (hr.2.trans hx')) hr.1
    refine ⟨_,(((hasDerivAt_id' r).fun_mul (Real.hasDerivAt_cos r)).sub
      (Real.hasDerivAt_sin r)).add (((hasDerivAt_id' r).fun_pow 2 |>.div_const 3).fun_mul
        (Real.hasDerivAt_sin r)),?_⟩
    norm_num
    linarith
  simpa [f] using hh

theorem sin_decay {x y : ℝ} (hx : 0 < x) (hy : x ≤ y) (hy' : y ≤ π) :
    x*sin y ≤ y*sin x*Real.exp (-(y^2-x^2)/6) := by
  let f := fun r : ℝ => (sin r/r) * Real.exp (r^2/6)
  have hh : f y ≤ f x := by
    apply decreasing hy
    intro r hr
    have h := hx.trans_le hr.1
    refine ⟨_,((Real.hasDerivAt_sin r).div (hasDerivAt_id' r) h.ne').fun_mul
      ((((hasDerivAt_id' r).fun_pow 2).div_const 6).exp),?_⟩
    have h₁ := mul_le_mul_of_nonneg_right (xcos_strong h.le (hr.2.trans hy')) (Real.exp_pos (r^2/6)).le
    norm_num
    field_simp
    linarith
  have hy0 := hx.trans_le hy
  unfold f at hh
  rw [show -(y^2-x^2)/6=x^2/6-y^2/6 by ring,Real.exp_sub,← mul_div_assoc,
    le_div_iff₀ (Real.exp_pos _)]
  field_simp at hh
  linarith

theorem sin_lower3 {x : ℝ} (hx : 0 ≤ x) : x-x^3/6 ≤ sin x := by
  let f := fun r : ℝ => sin r - (r-r^3/6)
  have h : f 0 ≤ f x := by
    apply increasing hx
    intro r _
    refine ⟨_,(Real.hasDerivAt_sin r).sub ((hasDerivAt_id' r).sub
      (((hasDerivAt_id' r).fun_pow 3).div_const 6)),?_⟩
    norm_num
    linarith [Real.one_sub_sq_div_two_le_cos (x:=r)]
  simpa [f,sub_nonneg] using h

end Narayana.Arc
