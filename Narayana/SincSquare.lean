module

public import Narayana.ShapeFactors
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

@[expose] public section

noncomputable section
namespace Narayana.Wing
open Finset Real MeasureTheory Arc
open scoped Topology

variable {x y z t : ℝ}

def chord (x t : ℝ) := t^2 * sinc (x*t/2)^2

theorem sinc_upper (hz : 0 ≤ z) : sinc z ^ 2 * (1+z^2/3) ≤ 1 := by
  rcases hz.eq_or_lt with rfl|hp
  · simp
  rw [Real.sinc_of_ne_zero hp.ne',div_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity),one_mul]
  by_cases hh : π/2 ≤ z
  · have hs := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_one z) 2
    rw [sq_abs,one_pow] at hs
    refine (mul_le_of_le_one_left (by positivity) hs).trans ?_
    nlinarith [Real.pi_gt_three]
  have h₀ : z ≤ π/2 := le_of_not_ge hh
  let g := fun v => v - sin v*cos v - v*sin v^2/3 - v^2*sin v*cos v/3
  have hg {w : ℝ} (hw : w ∈ Set.Icc 0 z) : 0 ≤ g w := by
    have he : g 0 ≤ g w := by
      apply increasing hw.1
      intro r hr
      have hr' := hr.1
      have hl := hr.2.trans (hw.2.trans h₀)
      have hu : r ≤ π := by linarith [Real.pi_pos]
      have hs := Real.sin_nonneg_of_nonneg_of_le_pi hr' hu
      have hc := Real.cos_nonneg_of_mem_Icc (show r ∈ Set.Icc (-(π/2)) (π/2) from
        ⟨by linarith [Real.pi_pos],hl⟩)
      have hd := hasDerivAt_id' r
      have ha := Real.hasDerivAt_sin r
      have hb := Real.hasDerivAt_cos r
      refine ⟨_,((hd.fun_sub (ha.fun_mul hb)).fun_sub
        ((hd.fun_mul (ha.fun_pow 2)).div_const 3)).fun_sub
        ((((hd.fun_pow 2).fun_mul ha).fun_mul hb).div_const 3),?_⟩
      norm_num
      have hsc := xcos_le_sin hr' hu
      have hq := pow_le_pow_left₀ (mul_nonneg hr' hc) hsc 2
      rw [mul_pow] at hq
      linarith [Real.sin_sq_add_cos_sq r,mul_le_mul_of_nonneg_left hsc hs,
        mul_nonneg (sq_nonneg r) (sq_nonneg (sin r))]
    simpa [g] using he
  let f := fun v => v^2 - sin v ^ 2 * (1+v^2/3)
  have he : f 0 ≤ f z := by
    apply increasing hz
    intro r hr
    have hd := (hasDerivAt_id' r).fun_pow 2
    refine ⟨_,hd.fun_sub (((Real.hasDerivAt_sin r).fun_pow 2).fun_mul
      ((hd.div_const 3).const_add 1)),?_⟩
    have ha := hg hr
    unfold g at ha
    norm_num
    linarith
  simpa [f,sub_nonneg] using he

theorem sinc_lower (hz : 0 ≤ z) : 1-z^2/6 ≤ sinc z := by
  rcases hz.eq_or_lt with rfl|hp
  · simp
  rw [Real.sinc_of_ne_zero hp.ne',le_div_iff₀ hp]
  linarith [sin_lower3 hz]

theorem chord_eq (hx : 0 < x) (t : ℝ) : chord x t = (2*sin (x*t/2)/x)^2 := by
  by_cases ht : t = 0
  · simp [chord,ht]
  rw [chord,Real.sinc_of_ne_zero (by exact div_ne_zero (mul_ne_zero hx.ne' ht) (by norm_num))]
  field_simp

theorem chord_nn (x t : ℝ) : 0 ≤ chord x t := by unfold chord; positivity

theorem chord_le (x t : ℝ) : chord x t ≤ t^2 := by
  have hs := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sinc_le_one (x*t/2)) 2
  rw [sq_abs,one_pow] at hs
  exact mul_le_of_le_one_right (sq_nonneg t) hs

theorem chord_low (hx : 0 < x) (ht : 0 ≤ t) :
    t^2*(1-x^2*t^2/12) ≤ chord x t := by
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg t)
  linarith [sinc_lower (show 0 ≤ x*t/2 by positivity),sq_nonneg (sinc (x*t/2)-1)]

theorem chord_inc (hx : 0 < x) (hz : 0 ≤ z) (ht : z ≤ t) (hπ : x*t ≤ π) :
    chord x z ≤ chord x t := by
  rw [chord_eq hx,chord_eq hx]
  have he : 0 ≤ sin (x*z/2) := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
    (by linarith [mul_le_mul_of_nonneg_left ht hx.le,Real.pi_pos])
  gcongr
  exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos,mul_nonneg hx.le hz])
    (by linarith) (by gcongr)

theorem chord_dec (hx : 0 < x) (hy : x ≤ y) (ht : 0 ≤ t) (hπ : x*t ≤ π) :
    chord y t ≤ chord x t := by
  have hy0 := hx.trans_le hy
  rcases ht.eq_or_lt with rfl|ht'
  · simp [chord]
  have hl : 0 ≤ sin (x*t/2) := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
    (by linarith [Real.pi_pos])
  have h : |sin (y*t/2)| * x ≤ sin (x*t/2)*y := by
    rcases le_total (y*t/2) π with h|h
    · rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) h)]
      apply le_of_mul_le_mul_left _ ht'
      linarith [sin_scale (by positivity : 0 < x*t/2) (by gcongr : x*t/2 ≤ y*t/2) h]
    have h₁ := Real.mul_le_sin (show 0 ≤ x*t/2 by positivity) (by linarith)
    have h₂ : x*t ≤ π*sin (x*t/2) := by
      have hh := mul_le_mul_of_nonneg_left h₁ Real.pi_pos.le
      have := Real.pi_pos
      field_simp at hh
      linarith
    apply le_of_mul_le_mul_left _ ht'
    linarith [mul_le_mul_of_nonneg_right h hl,
      mul_le_mul_of_nonneg_right (Real.abs_sin_le_one (y*t/2)) (show 0 ≤ x*t by positivity),
      mul_nonneg Real.pi_pos.le hl]
  rw [chord_eq hx,chord_eq hy0,← sq_abs (2*sin (y*t/2)/y),abs_div,abs_mul,abs_of_pos hy0,
    abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact pow_le_pow_left₀ (by positivity) ((div_le_div_iff₀ hy0 hx).mpr (by linarith)) 2

end Narayana.Wing
