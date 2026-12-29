module

public import Narayana.Oscillation
public import Narayana.SineScale
public import Narayana.Exponential

@[expose] public section

noncomputable section
namespace Narayana.Arc
open Finset Real MeasureTheory
open scoped Topology

/-! Comparing individual factors on the two joining segments. -/

theorem sinh_compare {s x y : ℝ} (hs : 0 < s) (hx : 0 < x) (hxy : x ≤ y) :
    sinh (s*x/2)*y ≤ x*sinh (s*y/2) := by
  have h := sinh_scale (by positivity : 0 < s*x/2) (show s*x/2 ≤ s*y/2 by gcongr)
  apply le_of_mul_le_mul_left _ hs
  linarith

theorem ratio_lower {s t x y r a b : ℝ} (hs : 0 < s) (hs' : s ≤ a)
    (ht : 0 < b) (ht' : b ≤ t) (hu : t ≤ π) (hx : 0 < x) (hxy : x ≤ y)
    (hy : y ≤ 1) (hr : 0 ≤ r) (he : r*sinh (a*y/2) ≤ sin (b*y/2)) :
    r ≤ ratio s t x := by
  have hy0 := hx.trans_le hxy
  have ht0 := ht.trans_le ht'
  have hz : t*y/2 ≤ π/2 := by gcongr; exact mul_le_of_le_one_right ht0.le hy |>.trans hu
  have h₁ := sin_scale (by positivity : 0 < b*x/2) (show b*x/2 ≤ b*y/2 by gcongr)
    (show b*y/2 ≤ π from le_trans (by gcongr : b*y/2 ≤ t*y/2) (by linarith [Real.pi_pos]))
  have h₂ : sin (b*x/2) ≤ |sin (t*x/2)| := by
    apply le_trans _ (le_abs_self _)
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by have := Real.pi_pos; linarith [show 0 < b*x by positivity])
      (le_trans (by gcongr : t*x/2 ≤ t*y/2) hz) (by gcongr)
  have h₃ := (sinh_compare hs hx hxy).trans (mul_le_mul_of_nonneg_left
    (Real.sinh_le_sinh.mpr (by gcongr : s*y/2 ≤ a*y/2)) hx.le)
  rw [ratio,le_div_iff₀ (Real.sinh_pos_iff.mpr (by positivity))]
  apply le_of_mul_le_mul_left _ hy0
  have h₄ : x*sin (b*y/2) ≤ y*sin (b*x/2) := by
    apply le_of_mul_le_mul_left _ ht
    linarith
  linarith [mul_le_mul_of_nonneg_left h₃ hr,mul_le_mul_of_nonneg_left he hx.le,
    mul_le_mul_of_nonneg_left h₂ hy0.le]

theorem ratio_upper {s t x y c : ℝ} (hs : 0 < s) (hx : 0 < x) (hxy : x ≤ y)
    (hc : 0 ≤ c) (he : x*|sin (t*y/2)| ≤ y*|sin (t*x/2)| * c) :
    ratio s t y ≤ c * ratio s t x := by
  have hy := hx.trans_le hxy
  have h₁ := Real.sinh_pos_iff.mpr (by positivity : 0 < s*x/2)
  have h₂ := Real.sinh_pos_iff.mpr (by positivity : 0 < s*y/2)
  rw [ratio,ratio,← mul_div_assoc,div_le_div_iff₀ h₂ h₁]
  apply le_of_mul_le_mul_left _ hx
  linarith [mul_le_mul_of_nonneg_right he h₁.le,
    mul_le_mul_of_nonneg_right (sinh_compare hs hx hxy)
      (show 0 ≤ |sin (t*x/2)| * c by positivity)]

theorem ratio_half {s t x y : ℝ} (hs : 0 < s) (ht : 0 < t) (ht' : t ≤ π)
    (hx : 0 < x) (hx' : x ≤ 1) (hy : x ≤ y) (hh : π ≤ t*y/2) :
    ratio s t y ≤ (1/2) * ratio s t x := by
  apply ratio_upper hs hx hy (by norm_num)
  have h₁ := Real.mul_le_sin (by positivity : 0 ≤ t*x/2)
    (show t*x/2 ≤ π/2 by linarith [(mul_le_of_le_one_right ht.le hx').trans ht'])
  have hp := Real.pi_pos
  have h₂ : t*x ≤ π * |sin (t*x/2)| := by
    have ha := mul_le_mul_of_nonneg_left (h₁.trans (le_abs_self _)) hp.le
    rw [← mul_assoc,mul_div_cancel₀ _ hp.ne'] at ha
    linarith
  apply le_of_mul_le_mul_left _ ht
  have h₃ := mul_le_mul_of_nonneg_right hh (abs_nonneg (sin (t*x/2)))
  linarith [mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (t*y/2))
    (show 0 ≤ t*x by positivity)]

end Narayana.Arc
