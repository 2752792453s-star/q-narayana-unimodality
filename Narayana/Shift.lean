module

public import Narayana.Tilt

@[expose] public section

noncomputable section
namespace Narayana.Arc
open Finset Real MeasureTheory
open scoped Topology

/-! Control in the real direction. -/

variable {M : Average} {v u s t d : ℝ} {H : ℂ → ℂ}

theorem ψ_axis (u z : ℝ) : ψ u z = (axisLog u z : ℂ) := by
  unfold ψ factor axisLog
  push_cast
  rfl

theorem log_axis (h : Mix M v) (s : ℝ) :
    localLog M s = (M (axisLog s) : ℂ) := by
  have e : ψr s = axisLog s := by funext z; rw [ψr,ψ_axis,Complex.ofReal_re]
  have ei : ψi s = fun _ => 0 := by funext z; rw [ψi,ψ_axis,Complex.ofReal_im]
  rw [localLog,e,ei,h.const,mul_zero,pt_zero]

theorem axis_pointwise (hu : 0 ≤ u) (hs : 0 ≤ s) {z : ℝ} (hz : z ∈ window) :
    (axisLog s z - axisLog u z) - (s-u)*slope u z ≤ (s-u)^2 := by
  have z0 := hz.1
  have hl : 1 ≤ (1+z*u^2)^2*(1+z*s^2) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))
      (le_add_of_nonneg_right (by positivity))
  have he : (axisLog s z - axisLog u z) - (s-u)*slope u z =
      (s-u)^2 * ((1-z*u*(u+2*s))/((1+z*u^2)^2*(1+z*s^2))) := by
    unfold axisLog slope
    field_simp
    ring
  rw [he]
  apply mul_le_of_le_one_right (sq_nonneg _)
  rw [div_le_one (by positivity)]
  exact (sub_le_self _ (by positivity)).trans hl

theorem axis_bound (h : Mix M v) (hu : 0 ≤ u) (hs : 0 ≤ s) :
    M (axisLog s) - M (axisLog u) - (s-u)*tilt M u ≤ v/2*(s-u)^2 := by
  have ha := cAxis s
  have hb := cAxis u
  have hc := continuousOn_const (c:=s-u) (s:=window) |>.fun_mul (cSlope u)
  rw [tilt,← h.sub ha hb,← h.scale,← h.sub (ha.fun_sub hb) hc]
  exact h.upper ((ha.fun_sub hb).fun_sub hc) (fun _ hz => axis_pointwise hu hs hz)

theorem shift_bound (h : Mix M v) (hm : Models H M) (hu : 0 < u) (hs : 0 < s)
    (he : tilt M u = d) :
    ‖H s / H u‖ * Real.exp (-d*(s-u)) ≤ Real.exp (v/2*(s-u)^2) := by
  rw [hm _ hs (safe_axis s) _ hu,log_axis h,log_axis h,Complex.norm_exp,
    Complex.sub_re,Complex.ofReal_re,Complex.ofReal_re,← Real.exp_add]
  apply Real.exp_le_exp.mpr
  rw [← he]
  linarith [axis_bound h hu.le hs.le]

theorem kernel_norm {N : ℝ} (hn : H s ≠ 0) :
    ‖kernel N u d H (pt s t)‖ =
      ‖pref N (pt s t)‖ * (‖H (pt s t)‖ / ‖H s‖) *
        (‖H s / H u‖ * Real.exp (-d*(s-u))) := by
  rw [kernel,norm_mul,norm_mul,Complex.norm_exp,norm_div,norm_div,
    ← Complex.ofReal_neg,Complex.re_ofReal_mul,Complex.sub_re,Complex.ofReal_re,pt_re]
  have he := norm_ne_zero_iff.mpr hn
  rw [mul_assoc,mul_assoc,← mul_assoc (‖H (pt s t)‖ / ‖H s‖),div_mul_div_cancel₀ he]

theorem kernel_norm_same {N : ℝ} :
    ‖kernel N u d H (pt u t)‖ = ‖pref N (pt u t)‖ * (‖H (pt u t)‖ / ‖H u‖) := by
  rw [kernel,norm_mul,norm_mul,Complex.norm_exp,norm_div,← Complex.ofReal_neg,
    Complex.re_ofReal_mul,Complex.sub_re,Complex.ofReal_re,pt_re,sub_self,mul_zero,
    Real.exp_zero,mul_one]

end Narayana.Arc
