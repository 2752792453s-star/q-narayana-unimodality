module

public import Narayana.Height

@[expose] public section

noncomputable section
namespace Narayana.Wing
open Finset Real MeasureTheory Arc
open scoped Topology

/-! Continuous argument on the full circle. In the logarithm we use
only 1 - exp(-2z), whose real part is strictly positive. -/
variable {x : ℝ}

def spot (x t : ℝ) := pt (x/2) (x*t/2)
def liftSh (x t : ℝ) := spot x t + Complex.log (1 - Complex.exp (-2*spot x t))
def angle (x t : ℝ) := (liftSh x t).im - (liftSh x 0).im

theorem off_cut (hx : 0 < x) (t : ℝ) :
    1 - Complex.exp (-2*spot x t) ∈ Complex.slitPlane := by
  refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
  rw [Complex.sub_re,Complex.one_re,sub_pos]
  apply lt_of_le_of_lt (Complex.re_le_norm _)
  rw [Complex.norm_exp,Real.exp_lt_one_iff,show -2*spot x t = -(spot x t+spot x t) by ring,
    Complex.neg_re,Complex.add_re,spot,pt_re]
  linarith

theorem spot_sh (x t : ℝ) : Complex.sinh (spot x t) = sh x (pt 1 t) := by
  rw [sh_pt,one_mul,mul_comm t x]
  rfl

theorem lift_exp (hx : 0 < x) (t : ℝ) :
    Complex.exp (liftSh x t) = 2 * Complex.sinh (spot x t) := by
  rw [liftSh,Complex.exp_add,Complex.exp_log (Complex.slitPlane_ne_zero (off_cut hx t)),
    Complex.sinh,mul_sub,mul_one,← Complex.exp_add,show spot x t + -2*spot x t= -spot x t by ring]
  ring

theorem spot_deriv (x t : ℝ) :
    HasDerivAt (spot x) ((x:ℂ)/2 * Complex.I) t := by
  have hd := ((((hasDerivAt_id' t).const_mul x).div_const 2).ofReal_comp.mul_const
    Complex.I).const_add ((x/2:ℝ):ℂ)
  convert! hd using 1
  push_cast
  ring

theorem lift_deriv (hx : 0 < x) (t : ℝ) :
    HasDerivAt (liftSh x)
      (((x:ℂ)/2 * (Complex.cosh (spot x t)/Complex.sinh (spot x t))) * Complex.I) t := by
  have hd := spot_deriv x t
  have h₁ := ((hd.const_mul (-2)).cexp).const_sub 1
  have h₂ := hd.fun_add ((Complex.hasDerivAt_log (off_cut hx t)).comp t h₁)
  have he := h₂.cexp
  have hg := ((Complex.hasDerivAt_sinh _).comp t hd).const_mul 2
  change HasDerivAt (fun v => Complex.exp (liftSh x v)) (Complex.exp (liftSh x t) * _) t at he
  simp only [lift_exp hx] at he
  have hh := he.unique hg
  convert! h₂ using 1
  have hn : Complex.sinh (spot x t) ≠ 0 := by
    rw [spot_sh]
    exact sh_ne hx (by simp)
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2:ℂ) ≠ 0) hn)
  rw [hh]
  field_simp

theorem cosh_pt (s t : ℝ) : Complex.cosh (pt s t) =
    pt (cosh s * cos t) (sinh s * sin t) := by
  rw [pt,Complex.cosh_add,Complex.cosh_mul_I,Complex.sinh_mul_I,pt]
  push_cast
  ring

theorem coth_re (s t : ℝ) :
    (Complex.cosh (pt s t)/Complex.sinh (pt s t)).re =
      cosh s*sinh s/(sinh s^2+sin t^2) := by
  rw [Complex.div_re,← Complex.sq_norm,norm_sinh_pt,cosh_pt,sinh_pt,pt_re,pt_re,pt_im,pt_im,
    ← add_div]
  congr 1
  linear_combination (cosh s*sinh s)*Real.sin_sq_add_cos_sq t

theorem angle_deriv (hx : 0 < x) (t : ℝ) :
    HasDerivAt (angle x) (cothTerm x - drift t x) t := by
  have hd := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (lift_deriv hx t)).sub_const
    (liftSh x 0).im
  convert! hd using 1
  change _ = ((_ * _)*Complex.I : ℂ).im
  rw [Complex.mul_I_im,← Complex.ofReal_ofNat,← Complex.ofReal_div,Complex.re_ofReal_mul,
    spot,coth_re,drift_eq hx,cothTerm]
  have hs := Real.sinh_pos_iff.mpr (show 0 < x/2 by positivity)
  field_simp
  ring

theorem one_polar (hx : 0 < x) (t : ℝ) :
    sh x (pt 1 t) / sh x 1 = Complex.exp (pt (ell t x) (angle x t)) := by
  have he : sh x (pt 1 t) / sh x 1 = Complex.exp (liftSh x t - liftSh x 0) := by
    rw [Complex.exp_sub,lift_exp hx,lift_exp hx,spot_sh,spot_sh,pt_zero,Complex.ofReal_one,
      mul_div_mul_left _ _ (by norm_num : (2:ℂ) ≠ 0)]
  have hn := norm_ne_zero_iff.mpr (sh_ne (w:=1) hx (by simp))
  have hh := congrArg norm he
  rw [norm_div,sh_norm one_pos hx,Complex.ofReal_one,mul_div_cancel_left₀ _ hn,
    Complex.norm_exp] at hh
  replace hh := Real.exp_injective hh
  rw [he]
  congr 1
  exact Complex.ext (by rw [pt_re]; exact hh.symm) (by rw [pt_im,angle,Complex.sub_im])

end Narayana.Wing
