module

public import Narayana.Pointwise
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

@[expose] public section

noncomputable section
namespace Narayana.Arc
open Finset Real MeasureTheory
open scoped Topology

/-! The three needed moments. Integration by parts is used on [0,1]
and only the zeroth moment is extended to the half-line. -/

def moment (v : ℝ) (n : ℕ) := ∫ t in (0:ℝ)..1, gauss v n t

theorem cGauss (v : ℝ) (n : ℕ) : Continuous (gauss v n) := by unfold gauss; fun_prop

theorem cCost (v : ℝ) : Continuous (cost v) := by unfold cost gauss; fun_prop

theorem moment_zero {v : ℝ} (hv : 0 < v) : moment v 0 ≤ 1.58/√v := by
  have hf := integrable_exp_neg_mul_sq (by positivity : 0 < 0.315*v)
  have hg : (∫ t in Set.Ioc (0:ℝ) 1, Real.exp (-(0.315*v)*t^2)) ≤
      ∫ t in Set.Ioi (0:ℝ), Real.exp (-(0.315*v)*t^2) := by
    apply MeasureTheory.setIntegral_mono_set hf.integrableOn
    · exact Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le
    · exact Filter.Eventually.of_forall fun _ hx => hx.1
  rw [integral_gaussian_Ioi] at hg
  simp only [moment,gauss,pow_zero,one_mul,intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  simp only [neg_mul] at hg ⊢
  refine hg.trans ?_
  rw [div_mul_eq_div_div,Real.sqrt_div (by positivity),div_right_comm]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hp := Real.pi_lt_d4
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2),Real.sqrt_le_iff]
  exact ⟨by norm_num, (div_le_iff₀ (by norm_num)).mpr (by linarith)⟩

theorem gauss_deriv (v t : ℝ) (n : ℕ) :
    HasDerivAt (gauss v (n+1))
      (((n:ℝ)+1)*gauss v n t - 0.63*v*gauss v (n+2) t) t := by
  have hd := ((hasDerivAt_id' t).fun_pow (n+1)).fun_mul
    (((hasDerivAt_id' t).fun_pow 2).const_mul (-0.315*v)).exp
  unfold gauss
  convert hd using 1
  simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,show 2-1=1 by rfl,
    pow_succ,Nat.cast_ofNat]
  ring

theorem moment_step (v : ℝ) (n : ℕ) :
    0.63*v*moment v (n+2) ≤ ((n:ℝ)+1)*moment v n := by
  have h₁ := continuous_const (y:=((n:ℝ)+1)) |>.fun_mul (cGauss v n)
  have h₂ := continuous_const (y:=0.63*v) |>.fun_mul (cGauss v (n+2))
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a:=(0:ℝ)) (b:=1) (f:=gauss v (n+1)) (f':=fun t =>
      ((n:ℝ)+1)*gauss v n t - 0.63*v*gauss v (n+2) t)
    (fun t _ => gauss_deriv v t n) ((h₁.sub h₂).intervalIntegrable _ _)
  rw [intervalIntegral.integral_sub (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at he
  rw [← sub_nonneg,moment,moment,he]
  simp [gauss,(Real.exp_pos _).le]

theorem cost_integral {v : ℝ} (hv : 0 < v) :
    (∫ t in (0:ℝ)..1, cost v t) ≤ 6.61 / (v * √v) := by
  have h₁ := (cGauss v 6).intervalIntegrable (0:ℝ) 1 (μ:=volume)
  have h₂ := (cGauss v 4).intervalIntegrable (0:ℝ) 1 (μ:=volume)
  unfold cost
  rw [intervalIntegral.integral_add (h₁.const_mul _) (h₂.const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  change 0.51*0.25^2*v^2*moment v 6 + 0.30*v*moment v 4 ≤ _
  have h₀ := moment_zero hv
  have h₂' := moment_step v 0
  have h₄ := moment_step v 2
  have h₆ := moment_step v 4
  norm_num only [Nat.cast_zero,Nat.cast_ofNat,zero_add,show (2:ℕ)+2=4 by rfl,
    show (4:ℕ)+2=6 by rfl] at h₂' h₄ h₆
  rw [le_div_iff₀ (by positivity : 0 < √v)] at h₀
  rw [le_div_iff₀ (by positivity)]
  linarith only [h₀,mul_le_mul_of_nonneg_right h₂' (Real.sqrt_nonneg v),
    mul_le_mul_of_nonneg_right h₄ (show 0 ≤ v*√v by positivity),
    mul_le_mul_of_nonneg_right h₆ (show 0 ≤ v^2*√v by positivity)]

end Narayana.Arc
