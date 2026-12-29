module

public import Narayana.Phase

@[expose] public section

noncomputable section
namespace Narayana.Wing
open Finset Real MeasureTheory Arc
open scoped Topology

/-! The difference of the two adjacent coefficients introduces
a single sinh factor. The following bounds include its phase. -/

variable {m a b : ℕ} {u M t W c r : ℝ}

theorem amp_sq (hM : 0 < M) (t : ℝ) :
    ‖amp M t‖^2 ≤ 1 + t^2 := by
  have hx : 0 < 1/M := by positivity
  have hh := height_nn (1/M) t
  rw [amp,one_polar hx,Complex.norm_exp,pt_re,← Real.exp_natCast_mul,Nat.cast_ofNat,
    ell_eq hx,Real.exp_log (by positivity)]
  exact add_le_add_right (height_bound hx t) _

theorem norm_amp (hM : 0 < M) (ht : 0 ≤ t) : ‖amp M t‖ ≤ 1+t := by
  nlinarith [amp_sq hM t,norm_nonneg (amp M t)]

theorem amp_re (hM : 0 < M) (t : ℝ) : (amp M t).re = cos (t/(2*M)) := by
  have hx := Real.sinh_pos_iff.mpr (show 0 < 1*(1/M)/2 by positivity)
  have he : sh (1/M) 1 = (sinh (1*(1/M)/2):ℂ) := by simpa using sh_axis 1 (1/M)
  rw [amp,he,Complex.div_ofReal_re,sh_pt,sinh_pt,pt_re,mul_div_cancel_left₀ _ hx.ne',
    show t*(1/M)/2=t/(2*M) by ring]

theorem amp_im (hm : 21 ≤ M) (ht : 0 ≤ t) : |(amp M t).im| ≤ 1.01*t := by
  have hM : 0 < M := by linarith
  have hh := amp_sq hM t
  rw [Complex.sq_norm,Complex.normSq_apply,amp_re hM] at hh
  have h₀ : (t/(2*M)) ≤ 0.025*t := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hm ht]
  have he := (Real.abs_sin_le_abs (x:=t/(2*M))).trans
    ((abs_of_nonneg (by positivity)).le.trans h₀)
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs] at h₁
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  linarith [Real.sin_sq_add_cos_sq (t/(2*M)),sq_nonneg t]

theorem amp_low (hm : 21 ≤ M) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0.999 ≤ (amp M t).re ∧ (amp M t).re ≤ 1 := by
  have hM : 0 < M := by linarith
  rw [amp_re hM]
  refine ⟨le_trans ?_ Real.one_sub_sq_div_two_le_cos,Real.cos_le_one _⟩
  have he : t/(2*M) ≤ 0.025 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  linarith [pow_le_pow_left₀ (by positivity) he 2]

theorem path_norm (m a b : ℕ) (u M t : ℝ) :
    ‖pathValue m a b u M t‖ = ‖amp M t‖ * Real.exp (-fall m a b u t) := by
  rw [pathValue,norm_mul,Complex.norm_exp,pt_re]

theorem path_real {x y : ℝ} (hm : 21 ≤ M) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (0.999-y^2/2-1.01*t*|y|)*Real.exp (-x) ≤
      (amp M t * Complex.exp (pt (-x) y)).re := by
  rw [Complex.mul_re,Complex.exp_re,Complex.exp_im,pt_re,pt_im]
  obtain ⟨hl,hh⟩ := amp_low hm ht ht'
  have h₁ : 0.999-y^2/2 ≤ (amp M t).re*cos y := by
    linarith [mul_le_mul_of_nonneg_left (Real.one_sub_sq_div_two_le_cos (x:=y))
      (by linarith : 0 ≤ (amp M t).re),mul_le_mul_of_nonneg_right hh (sq_nonneg y)]
  have h₂ : (amp M t).im*sin y ≤ 1.01*t*|y| := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul (amp_im hm ht) Real.abs_sin_le_abs (abs_nonneg _) (by positivity)
  linarith [mul_le_mul_of_nonneg_right (sub_le_sub h₁ h₂) (Real.exp_pos (-x)).le]

def weight (c W : ℝ) := 0.999 - (c^6/18 + 1.01*c^4/3)/W

theorem Control.pos (h : Control m a b u W) : 0 < W := by linarith [h.size]
theorem Control.root (h : Control m a b u W) : 0 < √W := Real.sqrt_pos.mpr h.pos

theorem Control.point (h : Control m a b u W) (hm : 21 ≤ M)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hc : t ≤ c/√W) :
    weight c W * Real.exp (-fall m a b u t) ≤ (pathValue m a b u M t).re := by
  have hw := h.pos
  have hr := h.root
  have h₁ := h.turn t ht
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) h₁ 2
  rw [sq_abs] at h₂
  have h₃ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 1.01*t by positivity)
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) (path_real hm ht ht')
  have h₄ := (le_div_iff₀ hr).mp hc
  have h₅ := pow_le_pow_left₀ (mul_nonneg ht hr.le) h₄ 6
  have h₆ := pow_le_pow_left₀ (mul_nonneg ht hr.le) h₄ 4
  rw [mul_pow,show √W^6=W^3 by rw [show 6=2*3 by decide,pow_mul,Real.sq_sqrt hw.le]] at h₅
  rw [mul_pow,show √W^4=W^2 by rw [show 4=2*2 by decide,pow_mul,Real.sq_sqrt hw.le]] at h₆
  rw [weight,sub_le_comm,sub_sub,le_div_iff₀ hw]
  linarith [mul_le_mul_of_nonneg_right h₂ hw.le,mul_le_mul_of_nonneg_right h₃ hw.le]

end Narayana.Wing
