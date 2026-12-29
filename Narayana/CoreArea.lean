module

public import Narayana.Peak

@[expose] public section

noncomputable section
namespace Narayana.Wing
open Finset Real MeasureTheory Arc
open scoped Topology

/-! The first interval in the rescaled variable contributes at
least the explicit polynomial integral supplied below. -/

variable {m a b : ℕ} {u M W t c w γ x d : ℝ}

theorem weight_anti (hw : 0 < w) (hx : 0 ≤ x) (hd : x ≤ d) :
    weight d w ≤ weight x w := by
  unfold weight
  gcongr

theorem Control.minorant (h : Control m a b u W) (hm : 21 ≤ M)
    (hw : 0 < w) (hh : w ≤ W) (hd : d^2 < w)
    (hg : 0 ≤ γ) (he : 1 ≤ 2*γ*(1-d^2/w)) (hn : 0 ≤ weight d w)
    (ht : 0 ≤ t) (ht' : t ≤ d/√W) :
    peak w γ (t*√W) ≤ (pathValue m a b u M t).re := by
  have hp := h.root
  have hx := (le_div_iff₀ hp).mp ht'
  have hs := scaled_sq h.pos ht ht'
  have hl : t^2 ≤ d^2/w := by
    rw [le_div_iff₀ hw]
    linarith [mul_le_mul_of_nonneg_right hh (sq_nonneg t)]
  have ht₂ : t^2 < 1 := hl.trans_lt ((div_lt_one hw).mpr hd)
  have ht₁ : t < 1 := by nlinarith
  have hb : 1 ≤ 2*γ*(1-t^2) := he.trans (by gcongr)
  have hmass : fall m a b u t ≤ γ*(t*√W)^2 := by
    rw [mul_pow,Real.sq_sqrt h.pos.le]
    have he' : W*t^2/(1-t^2) ≤ 2*γ*t^2*W := by
      rw [div_le_iff₀ (by linarith)]
      have hh' := h.pos
      linarith [mul_le_mul_of_nonneg_right hb (show 0 ≤ W*t^2 by positivity)]
    linarith [h.mass _ ht ht₁]
  have hn' := hn.trans (weight_anti hw (mul_nonneg ht hp.le) hx)
  have hwt := wt_bound hw hh (mul_nonneg ht hp.le) (le_refl (weight (t*√W) w))
  have hle : weight (t*√W) w ≤ 1 := by
    unfold weight
    have hz : 0 ≤ ((t*√W)^6/18+1.01*(t*√W)^4/3)/w := by positivity
    linarith
  refine le_trans ?_ (h.point hm ht ht₁.le ((le_div_iff₀ hp).mpr (le_refl (t*√W))))
  refine le_trans ?_ (mul_le_mul hwt (Real.exp_le_exp.mpr (neg_le_neg hmass))
    (Real.exp_pos _).le (hn'.trans hwt))
  have hx₀ : 0 ≤ γ*(t*√W)^2 := by positivity
  have he₀ := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx₀)
  unfold peak
  linarith [lower7_ok hx₀,mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr he₀)]

theorem Control.integrated (h : Control m a b u W) (hm : 21 ≤ M)
    (hf : Continuous (pathValue m a b u M)) (hw : 0 < w) (hh : w ≤ W) (hd : d^2 < w)
    (hg : 0 ≤ γ) (he : 1 ≤ 2*γ*(1-d^2/w))
    (hd₀ : 0 ≤ d) (hdc : d ≤ c) (hc : c ≤ √W) (hn : 0 ≤ weight c w) :
    peakIntegral w γ d ≤ area (pathValue m a b u M) W 0 (c/√W) := by
  have hp := h.root
  have hwd := hn.trans (weight_anti hw hd₀ hdc)
  have hwc := wt_bound hw hh (hd₀.trans hdc) hn
  rw [← area_add hf W 0 (d/√W)]
  refine le_add_of_le_of_nonneg ?_ (area_nn (div_le_div_of_nonneg_right hdc hp.le) ?_)
  · have hct : Continuous (peak w γ) := by unfold peak lower7 weight; fun_prop
    have hc' := (hct.comp (continuous_id'.mul (continuous_const (y:=√W))))
    have he' := intervalIntegral.integral_mono_on (by positivity : (0:ℝ) ≤ d/√W)
      (hc'.intervalIntegrable _ _ (μ:=volume))
      ((Complex.continuous_re.comp hf).intervalIntegrable _ _)
      (fun _ h₁ => h.minorant hm hw hh hd hg he hwd h₁.1 h₁.2)
    change (∫ t in (0:ℝ)..d/√W, peak w γ (t*√W)) ≤ _ at he'
    rw [intervalIntegral.integral_comp_mul_right _ hp.ne',zero_mul,div_mul_cancel₀ _ hp.ne',
      smul_eq_mul,intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=peakIntegral w γ)
      (fun x _ => peak_deriv _ _ x) (hct.intervalIntegrable _ _),
      show peakIntegral w γ 0 = 0 by simp [peakIntegral],sub_zero] at he'
    rw [area_eq]
    exact (inv_mul_le_iff₀ hp).mp he'
  · intro t ht
    exact (mul_nonneg hwc (Real.exp_pos _).le).trans (h.point hm
      ((div_nonneg hd₀ hp.le).trans ht.1) (ht.2.trans ((div_le_one hp).mpr hc)) ht.2)

theorem Control.core (h : Control m a b u W) (hm : 21 ≤ M)
    (hf : Continuous (pathValue m a b u M)) (hsz : 216 ≤ w) (hh : w ≤ W)
    (hc : 2 ≤ c) (hc' : c ≤ √W) (hw : 0 ≤ weight c w) :
    1.16 ≤ area (pathValue m a b u M) W 0 (c/√W) := by
  have hl : 1 ≤ 2*0.51*(1-2^2/w) := by
    have he : 2^2/w ≤ 2^2/216 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsz
    linarith
  have ha : 1.16 ≤ peakIntegral w 0.51 2 := by
    have h₁ := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1) (by norm_num : (0:ℝ)<18*216)
      (mul_le_mul_of_nonneg_left hsz (by norm_num : (0:ℝ)≤18))
    have h₂ := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1.01) (by norm_num : (0:ℝ)<3*216)
      (mul_le_mul_of_nonneg_left hsz (by norm_num : (0:ℝ)≤3))
    unfold peakIntegral
    linarith
  exact ha.trans (h.integrated hm hf (by linarith) hh (by linarith) (by norm_num) hl
    (by norm_num) hc hc' hw)

end Narayana.Wing
