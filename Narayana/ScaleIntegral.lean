module

public import Narayana.Amplitude
public import Narayana.Exponential

@[expose] public section

noncomputable section
namespace Narayana.Wing
open Finset Real MeasureTheory Arc
open scoped Topology

/-! Contributions are reported in units of 1/√W. -/
variable {m a b : ℕ} {u M W s t l q c : ℝ} {f : ℝ → ℂ}

def area (f : ℝ → ℂ) (W l q : ℝ) := ∫ t in l..q, √W*(f t).re

theorem area_eq (f : ℝ → ℂ) (W l q : ℝ) :
    area f W l q = √W * ∫ t in l..q, (f t).re := intervalIntegral.integral_const_mul _ _

theorem area_add (hf : Continuous f) (W l q r : ℝ) :
    area f W l q + area f W q r = area f W l r := by
  have h : Continuous (fun t => √W*(f t).re) :=
    continuous_const.mul (Complex.continuous_re.comp hf)
  exact intervalIntegral.integral_add_adjacent_intervals (h.intervalIntegrable _ _)
    (h.intervalIntegrable _ _)

theorem area_lb (hf : Continuous f) (W : ℝ) (hl : l ≤ q)
    (h : ∀ t ∈ Set.Icc l q, c ≤ √W*(f t).re) :
    (q-l)*c ≤ area f W l q := by
  have hh : Continuous (fun t => √W*(f t).re) :=
    continuous_const.mul (Complex.continuous_re.comp hf)
  have hi := intervalIntegral.integral_mono_on hl (intervalIntegrable_const (c:=c))
    (hh.intervalIntegrable _ _ (μ:=volume)) h
  rwa [area,← smul_eq_mul,← intervalIntegral.integral_const]

theorem area_rect (hf : Continuous f) (hw : 0 < W) (hl : l ≤ q)
    (h : ∀ t ∈ Set.Icc (l/√W) (q/√W), c ≤ (f t).re) :
    (q-l)*c ≤ area f W (l/√W) (q/√W) := by
  have hh := area_lb hf W (div_le_div_of_nonneg_right hl (Real.sqrt_nonneg _))
    (fun t ht => mul_le_mul_of_nonneg_left (h t ht) (Real.sqrt_nonneg _))
  have hp := Real.sqrt_pos.mpr hw
  rwa [← sub_div,← mul_assoc,div_mul_cancel₀ _ hp.ne'] at hh

theorem area_nn (hl : l ≤ q) (h : ∀ t ∈ Set.Icc l q, 0 ≤ (f t).re) :
    0 ≤ area f W l q := intervalIntegral.integral_nonneg hl
      fun t ht => mul_nonneg (Real.sqrt_nonneg _) (h t ht)

theorem area_pos (h : 0 < area f W l q) : 0 < ∫ t in l..q, (f t).re := by
  rw [area_eq] at h
  exact pos_of_mul_pos_right h (Real.sqrt_nonneg W)

theorem wt_bound {w : ℝ} (hw : 0 < w) (hw' : w ≤ W)
    (_hc : 0 ≤ c) (h : s ≤ weight c w) : s ≤ weight c W :=
  h.trans (sub_le_sub_left (div_le_div_of_nonneg_left (by positivity) hw hw') _)

theorem scaled_sq (hw : 0 < W) (ht : 0 ≤ t) (hc : t ≤ c/√W) :
    W*t^2 ≤ c^2 := by
  have hp := Real.sqrt_pos.mpr hw
  have he := pow_le_pow_left₀ (mul_nonneg ht hp.le) ((le_div_iff₀ hp).mp hc) 2
  rwa [mul_pow,Real.sq_sqrt hw.le,mul_comm] at he

theorem small_fall (h : Control m a b u W) (hsz : 216 ≤ W) (ht : 0 ≤ t) (hc : t ≤ c/√W)
    (h₁ : c^2 < 216) (h₂ : 0 ≤ s) (h₃ : c^2 ≤ 2*s*(1-c^2/216)) :
    fall m a b u t ≤ s := by
  have hw := hsz
  have hq := scaled_sq h.pos ht hc
  have hl : t^2 ≤ c^2/216 := by
    rw [le_div_iff₀ (by norm_num)]
    linarith [mul_le_mul_of_nonneg_right hw (sq_nonneg t)]
  have ht' : t < 1 := by nlinarith
  have he := (div_le_iff₀ (show 0 < 1-t^2 by nlinarith)).mpr (show W*t^2 ≤ 2*s*(1-t^2)
    by linarith [mul_le_mul_of_nonneg_left hl h₂])
  linarith [(h.mass t ht ht').trans he]

theorem Control.step (h : Control m a b u W) (hsz : 216 ≤ W) (hm : 21 ≤ M)
    (hf : Continuous (pathValue m a b u M)) (hl : 0 ≤ l) (hl' : l ≤ q)
    (hq : q^2 < 216) (hs : 0 ≤ s) (hv : q^2 ≤ 2*s*(1-q^2/216))
    {b₀ w : ℝ} (hw : 0 ≤ w) (hwe : w ≤ weight q 216)
    (hb : b₀ ≤ w * Real.exp (-s)) :
    (q-l)*b₀ ≤ area (pathValue m a b u M) W (l/√W) (q/√W) := by
  apply area_rect hf h.pos hl'
  intro t ht
  have ht₀ := (div_nonneg hl (Real.sqrt_nonneg _)).trans ht.1
  have hq' := Real.le_sqrt_of_sq_le (hq.le.trans hsz)
  have ht₁ := ht.2.trans ((div_le_one h.root).mpr hq')
  have hm' := small_fall h hsz ht₀ ht.2 hq hs hv
  have he := wt_bound (by norm_num : (0:ℝ) < 216) hsz (hl.trans hl') hwe
  exact hb.trans ((mul_le_mul he (Real.exp_le_exp.mpr (neg_le_neg hm')) (Real.exp_pos _).le
    (hw.trans he)).trans (h.point hm ht₀ ht₁ ht.2))

end Narayana.Wing
