module

public import Narayana.SmallLoss
public import Narayana.Denominator

@[expose] public section

noncomputable section
namespace Narayana.Wing
open Finset Real MeasureTheory Arc
open scoped Topology

/-! Moving the real part from 1 to s. A convex change of variables
transfers the previous lower bound on the full oscillatory sum. -/

variable {x y s u t K : ℝ}

theorem cterm_inc (hx : 0 < x) (hy : x ≤ y) : cothTerm x ≤ cothTerm y := by
  apply increasing hy
  intro v hv
  have hp := hx.trans_le hv.1
  have h₀ : 0 < v/2 := by positivity
  have hs := Real.sinh_pos_iff.mpr h₀
  have hd := (hasDerivAt_id' v).div_const 2
  refine ⟨_,(hd.fun_mul hd.cosh).div hd.sinh hs.ne',?_⟩
  apply div_nonneg _ (sq_nonneg _)
  have h₁ := Real.self_le_sinh_iff.mpr h₀.le
  have h₂ := mul_le_mul_of_nonneg_left (Real.one_le_cosh (v/2)) hs.le
  linarith [congrArg (fun z => v*z) (Real.cosh_sq (v/2))]

theorem sinh_cross (hx : 0 < x) (hx' : x ≤ 1) (hs : 1 ≤ s) :
    sinh (s*x/2)*sinh (1/2) ≤ sinh (s/2)*sinh (x/2) := by
  let F := fun v => Real.log (sinh (v*x/2)) - Real.log (sinh (v*1/2))
  have he : F s ≤ F 1 := by
    apply decreasing hs
    intro v hv
    have hp := one_pos.trans_le hv.1
    refine ⟨_,(log_sinh_deriv hp hx).fun_sub (log_sinh_deriv hp one_pos),?_⟩
    exact sub_nonpos.mpr (div_le_div_of_nonneg_right
      (cterm_inc (by positivity) (by gcongr)) hp.le)
  have hp := one_pos.trans_le hs
  have h₁ := Real.sinh_pos_iff.mpr (show 0 < s*x/2 by positivity)
  have h₂ := Real.sinh_pos_iff.mpr (show 0 < s/2 by positivity)
  have h₃ := Real.sinh_pos_iff.mpr (show 0 < x/2 by positivity)
  have h₄ := Real.sinh_pos_iff.mpr (show (0:ℝ) < 1/2 by norm_num)
  simp only [F,mul_one,one_mul] at he
  rw [← Real.log_div h₁.ne' h₂.ne',← Real.log_div h₃.ne' h₄.ne',
    Real.log_le_log_iff (by positivity) (by positivity),div_le_div_iff₀ h₂ h₄] at he
  linarith

theorem shrink (hu : 0 < u) (hs : 1 ≤ s) (hu' : u ≤ s) (hx : 0 < x) (hx' : x ≤ 1)
    (hk : 0 ≤ K) (hk' : K*sinh (s/2)^2 ≤ 0.52^2) (t : ℝ) :
    K * ratio 1 t x ^ 2 ≤ ratio u t x ^ 2 := by
  have h₁ := Real.sinh_pos_iff.mpr (show 0 < u*x/2 by positivity)
  have h₂ := Real.sinh_pos_iff.mpr (show 0 < x/2 by positivity)
  have h₃ := Real.sinh_le_sinh.mpr (show u*x/2 ≤ s*x/2 by gcongr)
  have h₄ : 0.52 ≤ sinh (1/2) := by linarith [sinh_cubic (by norm_num : (0:ℝ) ≤ 1/2)]
  have he : sinh (u*x/2)*0.52 ≤ sinh (s/2)*sinh (x/2) :=
    (mul_le_mul h₃ h₄ (by norm_num) (h₁.le.trans h₃)).trans (sinh_cross hx hx' hs)
  have hi := pow_le_pow_left₀ (by positivity) he 2
  rw [mul_pow,mul_pow] at hi
  have ht : K*sinh (u*x/2)^2 ≤ sinh (x/2)^2 := by
    linarith [mul_le_mul_of_nonneg_left hi hk,mul_le_mul_of_nonneg_right hk' (sq_nonneg (sinh (x/2)))]
  rw [ratio,ratio,one_mul,div_pow,div_pow,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [mul_le_mul_of_nonneg_left ht (sq_nonneg |sin (t*x/2)|)]

def share (K : ℝ) := K*Real.exp 1.56/(1-K+K*Real.exp 1.56)

theorem share_range (hk : 0 ≤ K) (hk' : K ≤ 1) : 0 ≤ share K ∧ share K ≤ 1 := by
  have hp : 0 < 1-K+K*Real.exp 1.56 :=
    by linarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1.56) hk]
  exact ⟨div_nonneg (by positivity) hp.le,(div_le_one hp).mpr (by linarith)⟩

theorem chord_lower (hk : 0 ≤ K) (hk' : K ≤ 1) (x : ℝ) :
    (1+3.75*K)*Real.exp ((x-1.56)*share K) ≤ 1-K+K*Real.exp x := by
  have h₀ : 4.75 ≤ Real.exp 1.56 := by apply exp_lo 2 <;> norm_num [taylor]
  have hp : 0 < 1-K+K*Real.exp 1.56 :=
    by linarith [mul_le_mul_of_nonneg_left h₀ hk]
  have he := chord_exp (share_range hk hk').1 (share_range hk hk').2 0 (x-1.56)
  rw [zero_add,Real.exp_zero,zero_add,Real.exp_sub,mul_one] at he
  apply (mul_le_mul_of_nonneg_right (show 1+3.75*K ≤ 1-K+K*Real.exp 1.56 by
    linarith [mul_le_mul_of_nonneg_left h₀ hk]) (Real.exp_pos _).le).trans
  apply (mul_le_mul_of_nonneg_left he hp.le).trans
  unfold share
  exact le_of_eq (by field_simp; ring)

theorem chord_lift (hk : 0 ≤ K) (hk' : K ≤ 1) (he : K*x^2 ≤ y^2) :
    Real.log (1+3.75*K)/2 + (Real.log (1+x^2)/2-0.78)*share K ≤
      Real.log (1+y^2)/2 := by
  have h := chord_lower hk hk' (Real.log (1+x^2))
  rw [Real.exp_log (by positivity)] at h
  have hh : _ ≤ 1+y^2 := h.trans (by linarith)
  have hg := Real.log_le_log (by positivity) hh
  rw [Real.log_mul (by positivity) (by positivity),Real.log_exp] at hg
  linarith

end Narayana.Wing
