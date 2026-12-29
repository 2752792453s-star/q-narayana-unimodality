module

public import Narayana.Exponential
public import Narayana.Pointwise

@[expose] public section

noncomputable section
namespace Narayana.Arc
open Finset Real MeasureTheory
open scoped Topology

/-! Numerical budget for the other three legs. Use √v ≤ 0.079 N,
then compare only integer powers times exponentials. -/

def budget (N : ℝ) :=
  4*Real.exp (-0.17*N) + 26*Real.exp (-0.215*N)*(8*π) + 2.01*π*N^2*Real.exp (-0.248*N)

theorem decay (n : ℕ) {a b c : ℝ} (hn : 0 < n) (hb : 0 < b) (h : b ≤ a)
    (hc : (n:ℝ) ≤ c*b) : a^n * Real.exp (-c*a) ≤ b^n * Real.exp (-c*b) := by
  have hn' : 0 < (n:ℝ) := by positivity
  have h₁ : a ≤ b * Real.exp (c*(a-b)/n) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hb.le)
    rw [mul_add,mul_one,← sub_le_iff_le_add,← mul_div_assoc,le_div_iff₀ hn']
    linarith [mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr h)]
  have h₂ := pow_le_pow_left₀ (hb.le.trans h) h₁ n
  rw [mul_pow,← Real.exp_natCast_mul,mul_div_cancel₀ _ hn'.ne'] at h₂
  refine (mul_le_mul_of_nonneg_right h₂ (Real.exp_pos _).le).trans_eq ?_
  rw [mul_assoc,← Real.exp_add,show c*(a-b)+ -c*a = -c*b by ring]

theorem tail_exp₂ : Real.exp (-0.083*108) ≤ 0.000128 := by
  apply exp_hi 9 <;> norm_num [taylor]

theorem tail_exp₃ : Real.exp (-0.17*108) ≤ 0.000000011 := by
  apply exp_hi 19 <;> norm_num [taylor]

theorem tail_exp₄ : Real.exp (-0.215*108) ≤ 0.000000000083 := by
  apply exp_hi 24 <;> norm_num [taylor]

theorem tail_exp₅ : Real.exp (-0.248*108) ≤ 0.0000000000024 := by
  apply exp_hi 27 <;> norm_num [taylor]

theorem budget_nonneg {N : ℝ} : 0 ≤ budget N := by unfold budget; positivity

theorem budget_bound {N : ℝ} (hN : 108 ≤ N) :
    1.34 * 0.079 * N^3 * budget N < 0.05 := by
  have h₃ := (decay 3 (c:=0.17) (by decide) (by norm_num) hN (by norm_num)).trans
    (mul_le_mul_of_nonneg_left tail_exp₃ (by norm_num))
  have h₄ := (decay 3 (c:=0.215) (by decide) (by norm_num) hN (by norm_num)).trans
    (mul_le_mul_of_nonneg_left tail_exp₄ (by norm_num))
  have h₅ := (decay 5 (c:=0.248) (by decide) (by norm_num) hN (by norm_num)).trans
    (mul_le_mul_of_nonneg_left tail_exp₅ (by norm_num))
  have hn : 0 < N := by linarith
  have hp := mul_le_mul Real.pi_lt_d2.le h₄
    (show 0 ≤ N^3*Real.exp (-0.215*N) by positivity) (by norm_num)
  have hq := mul_le_mul Real.pi_lt_d2.le h₅
    (show 0 ≤ N^5*Real.exp (-0.248*N) by positivity) (by norm_num)
  unfold budget
  linarith only [h₃,hp,hq]

variable {N v u : ℝ} (p : Point N v u)
include p

theorem Point.root_upper : √v ≤ 0.079*N := by
  have hn := p.np
  rw [Real.sqrt_le_iff]
  exact ⟨by positivity,by nlinarith [p.vmax,mul_le_mul_of_nonneg_left p.big hn.le]⟩

theorem budget_small : budget N < 0.05*u/√v := by
  have hv := p.vp
  have hn := p.np
  rw [lt_div_iff₀ (by positivity)]
  have h : budget N * √v ≤ budget N * √v * (1.34*N^2*u) :=
    le_mul_of_one_le_right (mul_nonneg budget_nonneg (Real.sqrt_nonneg _)) p.inv
  have he := mul_le_mul_of_nonneg_left p.root_upper (show 0 ≤ 1.34*N^2*budget N by
    exact mul_nonneg (by positivity) budget_nonneg)
  have h' := mul_le_mul_of_nonneg_right he p.pos.le
  linarith only [h,h',mul_lt_mul_of_pos_right (budget_bound p.big) p.pos]

theorem Point.second_wide (hu : 0.2 ≤ u) : 4*Real.exp (-0.083*N) ≤ 0.025*u/√v := by
  have hv := p.vp
  have h := (decay 1 (c:=0.083) (by decide) (by norm_num) p.big (by norm_num)).trans
    (mul_le_mul_of_nonneg_left tail_exp₂ (by norm_num))
  rw [le_div_iff₀ (by positivity)]
  linarith only [h,hu,mul_le_mul_of_nonneg_right p.root_upper (Real.exp_pos (-0.083*N)).le]

theorem Point.second_close : 4*Real.exp (-0.2*N) ≤ 0.025*u/√v := by
  have hv := p.vp
  have hn := p.np
  have h₀ : Real.exp (-0.2*108) ≤ 0.00000000042 := by
    apply exp_hi 22 <;> norm_num [taylor]
  have h := (decay 3 (c:=0.2) (by decide) (by norm_num) p.big (by norm_num)).trans
    (mul_le_mul_of_nonneg_left h₀ (by norm_num))
  rw [le_div_iff₀ (by positivity)]
  have hp : 4*Real.exp (-0.2*N) * √v ≤ 4*Real.exp (-0.2*N)*√v*(1.34*N^2*u) :=
    le_mul_of_one_le_right (by positivity) p.inv
  have hr := mul_le_mul_of_nonneg_right p.root_upper
    (show 0 ≤ 4*Real.exp (-0.2*N)*(1.34*N^2*u) by have := p.pos; positivity)
  linarith only [hp,hr,mul_le_mul_of_nonneg_right h p.pos.le,p.pos]

theorem Point.second_narrow :
    u * (1.01+6.7*v)*Real.exp (-0.82*v) ≤ 0.025*u/√v := by
  have hv := p.vp
  have hs : √v ≤ 0.24*v := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity,by nlinarith [p.vmin,mul_le_mul_of_nonneg_left p.vmin hv.le]⟩
  have h₀ : Real.exp (-0.82*18) ≤ 0.00000039 := by
    apply exp_hi 15 <;> norm_num [taylor]
  have h := (decay 2 (c:=0.82) (by decide) (by norm_num) p.vmin (by norm_num)).trans
    (mul_le_mul_of_nonneg_left h₀ (by norm_num))
  have ha := mul_le_mul (show 1.01+6.7*v ≤ 7*v by linarith [p.vmin]) hs
    (Real.sqrt_nonneg _) (by positivity)
  have hb : (1.01+6.7*v)*√v*Real.exp (-0.82*v) ≤ 0.025 := by
    linarith only [mul_le_mul_of_nonneg_right ha (Real.exp_pos (-0.82*v)).le,h]
  rw [le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hb p.pos.le]

end Narayana.Arc
