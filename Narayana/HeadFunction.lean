module

public import Narayana.JoinConstants

@[expose] public section

noncomputable section
namespace Narayana.Arc
open Finset Real MeasureTheory
open scoped Topology

/-! The logarithmic lower bound contributed by each head factor. -/

def headL (r : ℝ) := Real.log (1+1.9^2*r^2)/2
def Lprime (r : ℝ) := 1.9^2*r/(1+1.9^2*r^2)
def penalty (r : ℝ) := 1/2+(3/4)*Real.log (2*r)

theorem deriv_head (r : ℝ) : HasDerivAt headL (Lprime r) r := by
  have hd := ((((hasDerivAt_id' r).fun_pow 2).const_mul (1.9^2)).const_add 1).log
    (by positivity : 1+1.9^2*r^2 ≠ 0)
  unfold headL Lprime
  convert hd.div_const 2 using 1
  norm_num
  ring

theorem head_nonneg (r : ℝ) : 0 ≤ headL r :=
  div_nonneg (Real.log_nonneg (le_add_of_nonneg_right (by positivity))) (by norm_num)

theorem deriv_order {a b : ℝ} (ha : 1 ≤ a) (hb : a ≤ b) : Lprime b ≤ Lprime a := by
  rw [Lprime,Lprime,div_le_div_iff₀ (by positivity) (by positivity)]
  have hp : 0 ≤ (1.9:ℝ)^2*a*b-1 := by nlinarith
  linarith [mul_nonneg hp (sub_nonneg.mpr hb)]

theorem head_1 : 0.76 ≤ headL 1 := by
  rw [headL,le_div_iff₀ (by norm_num),Real.le_log_iff_exp_le (by positivity)]
  apply exp_hi 2 <;> norm_num [taylor]

theorem head_53 : 1.20 ≤ headL (5/3) := by
  rw [headL,le_div_iff₀ (by norm_num),Real.le_log_iff_exp_le (by positivity)]
  apply exp_hi 3 <;> norm_num [taylor]

theorem head_small {r : ℝ} (hr : 1 ≤ r) (hr' : r ≤ 5/3) :
    0.72*r ≤ headL r := by
  let f := fun x => headL x-0.72*x
  have hd (x : ℝ) : HasDerivAt f (Lprime x-0.72) x := by
    simpa only [mul_one] using (deriv_head x).fun_sub ((hasDerivAt_id' x).const_mul 0.72)
  by_cases h : 0.72 ≤ Lprime r
  · have hh : f 1 ≤ f r := increasing hr (fun x hx =>
      ⟨_,hd x,sub_nonneg.mpr (h.trans (deriv_order hx.1 hx.2))⟩)
    unfold f at hh
    linarith [head_1]
  · have hh : f (5/3) ≤ f r := decreasing hr' (fun x hx =>
      ⟨_,hd x,sub_nonpos.mpr ((deriv_order hr hx.1).trans (le_of_not_ge h))⟩)
    unfold f at hh
    linarith [head_53]

theorem head_big {r : ℝ} (hr : 5/3 ≤ r) : -0.204 ≤ headL r - penalty r := by
  let f := fun x => headL x - penalty x
  have hm : f (5/3) ≤ f r := by
    apply increasing hr
    intro x hx
    have h₁ : 0 < x := by linarith [hx.1]
    have hd := ((((hasDerivAt_id' x).const_mul 2).log
      (by positivity : 2*x ≠ 0)).const_mul (3/4)).const_add (1/2)
    refine ⟨_,(deriv_head x).fun_sub hd,?_⟩
    rw [Lprime,sub_nonneg]
    field_simp
    nlinarith [hx.1]
  have ht : Real.log (2*(5/3)) ≤ 1.205 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    apply exp_lo 2 <;> norm_num [taylor]
  refine le_trans ?_ hm
  unfold f penalty
  linarith [head_53]

theorem head_le {r : ℝ} (hr : 5/3 ≤ r) : headL r ≤ Real.log (2*r) := by
  rw [headL,div_le_iff₀ (by norm_num),mul_comm (Real.log _),show 2*Real.log (2*r) = Real.log ((2*r)^2) by
      rw [Real.log_pow]; norm_num]
  apply Real.log_le_log (by positivity)
  nlinarith [pow_le_pow_left₀ (by norm_num) hr 2]

theorem log6 : Real.log 6 ≤ 1.8 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  apply exp_lo 2 <;> norm_num [taylor]

theorem head_three {r : ℝ} (hr : 3 ≤ r) : -0.10 ≤ headL r - penalty r := by
  have h : headL 3 - penalty 3 ≤ headL r - penalty r := by
    apply increasing (f:=fun z => headL z - penalty z) hr
    intro x hx
    have h₁ : 0 < x := by linarith [hx.1]
    have hd := ((((hasDerivAt_id' x).const_mul 2).log
      (by positivity : 2*x ≠ 0)).const_mul (3/4)).const_add (1/2)
    refine ⟨_,(deriv_head x).fun_sub hd,?_⟩
    rw [Lprime,sub_nonneg]
    field_simp
    nlinarith [hx.1]
  have h₀ : 1.75 ≤ headL 3 := by
    rw [headL,le_div_iff₀ (by norm_num),Real.le_log_iff_exp_le (by positivity)]
    apply exp_hi 4 <;> norm_num [taylor]
  refine le_trans ?_ h
  unfold penalty
  rw [show (2:ℝ)*3=6 by norm_num]
  linarith [log6]

theorem log216 : Real.log 216 ≤ 5.4 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  apply exp_lo 6 <;> norm_num [taylor]

theorem numeric_high {r N k : ℝ} (hn : 108 ≤ N) (hr : 5/3 ≤ r) (hr' : r ≤ N)
    (hk : k ≤ N/r) (hk' : N/r ≤ k+1) :
    0.78*N ≤ k*headL r + 0.16*(N/r) - 0.32 +
      (N*(1+Real.log 2)-(N/r+(k+1)*Real.log (2*r))-
        Real.log (2*r)*(N/(2*r)+1/2))/2 := by
  have hp : 0 < r := by linarith
  have hN : 0 < N := by linarith
  have hlog := Real.log_nonneg (show 1 ≤ 2*r by linarith)
  have h₁ := mul_le_mul_of_nonneg_left (head_le hr) (sub_nonneg.mpr hk)
  have h₂ := mul_le_mul_of_nonneg_right (show N/r-k ≤ 1 by linarith) hlog
  have h₃ := mul_le_mul_of_nonneg_right Real.log_two_gt_d9.le hN.le
  refine le_trans (b:=N*(1+Real.log 2)/2+(N/r)*(headL r-penalty r+0.16)-
    1.25*Real.log (2*r)-0.32) ?_ ?_
  · rcases le_total r 3 with h|h
    · have h₄ : N/r ≤ 0.6*N := (div_le_iff₀ hp).mpr
        (by linarith [mul_le_mul_of_nonneg_left hr hN.le])
      have h₅ := mul_le_mul_of_nonneg_left (head_big hr) (show 0 ≤ N/r by positivity)
      have h₆ := Real.log_le_log (by positivity : 0 < 2*r) (show 2*r ≤ 6 by linarith)
      linarith only [h₃,h₄,h₅,h₆,log6,hn]
    · have h₄ := mul_le_mul_of_nonneg_left (head_three h) (show 0 ≤ N/r by positivity)
      have h₅ := Real.log_le_sub_one_of_pos (by positivity : 0 < 2*r/216)
      rw [Real.log_div (by positivity) (by norm_num)] at h₅
      linarith only [h₃,h₄,h₅,log216,hr',hn,show 0 ≤ N/r by positivity]
  · unfold penalty
    rw [show N/(2*r) = N/r/2 by ring]
    linarith only [h₁,h₂]

end Narayana.Arc
