module

public import Narayana.Ratio
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

@[expose] public section

noncomputable section
namespace Narayana.Arc
open Finset Real MeasureTheory
open scoped Topology

/-! Conversion to logarithmic gaps, with rational endpoint bounds. -/

theorem gap_of {s t x y r E a : ℝ} (hr : 0 < r) (hx : r ≤ ratio s t x)
    (hy : ratio s t y^2 ≤ E * ratio s t x^2) (ha : 0 ≤ a)
    (he : Real.exp (2*a) * (1+E*r^2) ≤ 1+r^2) : a ≤ osc s t x - osc s t y := by
  have h₁ := Real.one_le_exp_iff.mpr (show 0 ≤ 2*a by positivity)
  have h₂ : Real.exp (2*a)*E ≤ 1 := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hr)
    linarith
  have h₃ := mul_nonneg (sub_nonneg.mpr h₂) (sub_nonneg.mpr (pow_le_pow_left₀ hr.le hx 2))
  rw [osc,osc,← sub_div,← Real.log_div (by positivity) (by positivity),
    le_div_iff₀ (by norm_num),mul_comm a,Real.le_log_iff_exp_le (by positivity),
    le_div_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left hy (Real.exp_pos (2*a)).le]

theorem sinh43 : 1.35 * sinh (0.86*1/2) ≤ sin (1.3*1/2) := by
  have h₁ : Real.exp 0.43 ≤ 1.538 := by apply exp_hi 1 <;> norm_num [taylor]
  have h₂ : 0.650 ≤ Real.exp (-0.43) := by apply exp_lo 1 <;> norm_num [taylor]
  rw [show (0.86:ℝ)*1/2=0.43 by norm_num,Real.sinh_eq]
  linarith [sin_lower3 (show (0:ℝ) ≤ 1.3*1/2 by norm_num)]

theorem sinh16 : 2.9 * sinh (1*(1/3)/2) ≤ sin (π*(1/3)/2) := by
  have h₁ : Real.exp (1/6) ≤ 1.182 := by apply exp_hi 1 <;> norm_num [taylor]
  have h₂ : 0.846 ≤ Real.exp (-(1/6)) := by apply exp_lo 1 <;> norm_num [taylor]
  rw [show (1:ℝ)*(1/3)/2=1/6 by norm_num,Real.sinh_eq,show π*(1/3)/2=π/6 by ring,Real.sin_pi_div_six]
  linarith

theorem sinh12 : 1.9 * sinh (1*1/2) ≤ sin (π*1/2) := by
  have h₁ : Real.exp (1/2) ≤ 1.649 := by apply exp_hi 1 <;> norm_num [taylor]
  have h₂ : 0.606 ≤ Real.exp (-(1/2)) := by apply exp_lo 1 <;> norm_num [taylor]
  rw [one_mul,Real.sinh_eq,mul_one,Real.sin_pi_div_two]
  linarith

theorem log379 : Real.exp (2*0.379)*(1+(2/π)^2*2.9^2) ≤ 1+2.9^2 := by
  have he : Real.exp (2*0.379) ≤ 2.1342 := by apply exp_hi 1 <;> norm_num [taylor]
  refine le_trans (show Real.exp (2*0.379)*(1+(2/π)^2*2.9^2) ≤
      2.1342*(1+(2/3.1415)^2*2.9^2) by gcongr; exact Real.pi_gt_d4.le) ?_
  norm_num

theorem log442 : Real.exp (2*0.442)*(1+(1/2)^2*1.9^2) ≤ 1+1.9^2 := by
  have he : Real.exp (2*0.442) ≤ 2.421 := by apply exp_hi 1 <;> norm_num [taylor]
  linarith

theorem chord_exp {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (a b : ℝ) :
    Real.exp (a+b*x) ≤ (1-x)*Real.exp a+x*Real.exp (a+b) := by
  have h := convexOn_exp.2 (Set.mem_univ a) (Set.mem_univ (a+b))
    (sub_nonneg.mpr hx') hx (by ring)
  simp only [smul_eq_mul,show (1-x)*a+x*(a+b)=a+b*x by ring] at h
  exact h

def ramp (x : ℝ) := 0.044 + 0.081*x
def cap (x : ℝ) := -1.69*(1+2*x)/12

theorem chord_log {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    Real.exp (2*ramp x) * (1+Real.exp (cap x)*1.35^2) ≤ 1+1.35^2 := by
  have e₁ : Real.exp 0.088 ≤ 1.0921 := by apply exp_hi 1 <;> norm_num [taylor]
  have e₂ : Real.exp (0.088+0.162) ≤ 1.2841 := by apply exp_hi 1 <;> norm_num [taylor]
  have e₃ : Real.exp (0.088-1.69/12) ≤ 0.9486 := by apply exp_hi 1 <;> norm_num [taylor]
  have e₄ : Real.exp (0.088-1.69/12+(0.162-1.69/6)) ≤ 0.8416 := by
    apply exp_hi 1 <;> norm_num [taylor]
  have bound {a b A B : ℝ} (ha : Real.exp a ≤ A) (hb : Real.exp (a+b) ≤ B) :
      Real.exp (a+b*x) ≤ (1-x)*A+x*B := by
    exact (chord_exp hx hx' a b).trans
      (add_le_add (mul_le_mul_of_nonneg_left ha (by linarith)) (mul_le_mul_of_nonneg_left hb hx))
  have h₁ := bound e₁ e₂
  have h₂ := bound e₃ e₄
  rw [mul_add,mul_one,← mul_assoc,← Real.exp_add,
    show 2*ramp x+cap x=0.088-1.69/12+(0.162-1.69/6)*x by unfold ramp cap; ring,
    show 2*ramp x=0.088+0.162*x by unfold ramp; ring]
  linarith

end Narayana.Arc
