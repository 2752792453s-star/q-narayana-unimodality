module

public import Narayana.Ratio

@[expose] public section

noncomputable section
namespace Narayana.Arc
open Finset Real MeasureTheory
open scoped Topology

/-! Uniform majorant for the high arc. The elementary bound
(3-x)/4 ≤ 1/sinh x avoids a two-dimensional integral. -/

def wall (x : ℝ) := Real.log (cosh (x/2)/sinh (x/2))

theorem wall_sq {x : ℝ} (hx : 0 < x) :
    Real.log (1+1/sinh (x/2)^2) = 2*wall x := by
  have hp := Real.sinh_pos_iff.mpr (by positivity : 0 < x/2)
  have h : 1+1/sinh (x/2)^2 = (cosh (x/2)/sinh (x/2))^2 := by
    rw [div_pow,Real.cosh_sq,add_div,div_self (pow_ne_zero 2 hp.ne')]
  rw [h,Real.log_pow,wall]
  norm_num

theorem osc_wall {x : ℝ} (hx : 0 < x) (t : ℝ) : osc 1 t x ≤ wall x := by
  rw [osc,div_le_iff₀ (by norm_num),mul_comm (wall x),← wall_sq hx]
  apply Real.log_le_log (by positivity)
  rw [ratio,one_mul,div_pow]
  have h := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_one (t*x/2)) 2
  rw [one_pow] at h
  gcongr

theorem wall_lower {x : ℝ} (hx : 0 < x) : Real.log (2/x) ≤ wall x := by
  apply Real.log_le_log (by positivity)
  rw [div_le_div_iff₀ hx (Real.sinh_pos_iff.mpr (by positivity))]
  linarith [sinh_le_xcosh (show 0 ≤ x/2 by positivity)]

theorem wall_deriv {x : ℝ} (hx : 0 < x) : HasDerivAt wall (-(1/sinh x)) x := by
  have hp := Real.sinh_pos_iff.mpr (by positivity : 0 < x/2)
  have hc := Real.cosh_pos (x/2)
  have hd := (hasDerivAt_id' x).div_const 2
  have he := (hd.cosh.fun_div hd.sinh hp.ne').log (div_ne_zero hc.ne' hp.ne')
  have hs : sinh x = 2*sinh (x/2)*cosh (x/2) := by
    simpa only [show 2*(x/2)=x by ring] using Real.sinh_two_mul (x/2)
  unfold wall
  convert he using 1
  rw [hs]
  field_simp
  nlinarith [Real.cosh_sq (x/2)]

theorem tangent {x : ℝ} (hx : 0 < x) : (3-x)/4 ≤ 1/sinh x := by
  have hs := Real.sinh_pos_iff.mpr hx
  have h₁ : (3-x)/4 ≤ Real.exp (2-x)/4 := by linarith [Real.add_one_le_exp (2-x)]
  have h₂ : Real.exp 2 ≤ 8 := by apply exp_hi 2 <;> norm_num [taylor]
  have h₃ : sinh x ≤ Real.exp x / 2 := by
    rw [Real.sinh_eq]
    linarith [Real.exp_pos (-x)]
  refine h₁.trans ?_
  rw [Real.exp_sub,div_le_div_iff₀ (by norm_num) hs,div_mul_eq_mul_div,div_le_iff₀ (Real.exp_pos _)]
  linarith [mul_le_mul_of_nonneg_right h₂ hs.le]

theorem wall_step {x a : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) :
    wall (1+x+a) ≤ wall (1+x) - a*(2-x-a/2)/4 := by
  let f := fun z => wall z + (3*z-z^2/2)/4
  have h : f (1+x+a) ≤ f (1+x) := by
    apply decreasing (by linarith)
    intro r hr
    have hp : 0 < r := by linarith [hr.1]
    refine ⟨_,(wall_deriv hp).add ((((hasDerivAt_id' r).const_mul 3).sub
      (((hasDerivAt_id' r).fun_pow 2).div_const 2)).div_const 4),?_⟩
    norm_num
    have ht := tangent hp
    rw [one_div] at ht
    linarith
  unfold f at h
  linarith

end Narayana.Arc
