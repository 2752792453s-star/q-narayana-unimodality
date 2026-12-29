module

public import Narayana.Mixture
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.EulerSineProd

@[expose] public section

noncomputable section
namespace Narayana.Arc
open Finset Real MeasureTheory
open scoped Topology

/-! Euler product on the imaginary axis, with all scale factors present. -/
open Filter

def factor (w : ℂ) (z : ℝ) : ℂ := 1 + (z:ℂ)*w^2
def sf (x : ℝ) (w : ℂ) : ℂ := sh x w / (x*w/2)
def sprodN (x : ℝ) (w : ℂ) (n : ℕ) := ∏ j ∈ range n, factor w (loc x j)

theorem arg_ne {w : ℂ} {x : ℝ} (hw : 0 < w.re) (hx : 0 < x) : (x:ℂ)*w/2 ≠ 0 := by
  have hn : w ≠ 0 := by intro e; simp [e] at hw
  exact div_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne') hn) (by norm_num)

theorem prod_limit {w : ℂ} {x : ℝ} (hw : 0 < w.re) (hx : 0 < x) :
    Tendsto (sprodN x w) atTop (𝓝 (sf x w)) := by
  let c := (x:ℂ)*w/2
  let r := c * Complex.I / π
  have hp : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have he : (π:ℂ)*r = c * Complex.I := mul_div_cancel₀ _ hp
  have eq (j : ℕ) : 1-r^2/((j:ℂ)+1)^2 = factor w (loc x j) := by
    unfold factor loc r c
    push_cast
    rw [div_pow,mul_pow,Complex.I_sq]
    have hn : (j:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
    field_simp
    ring
  have h := Complex.tendsto_euler_sin_prod r
  simp_rw [he,Complex.sin_mul_I,eq] at h
  have ht := h.div_const (c * Complex.I)
  have hn : c ≠ 0 := arg_ne hw hx
  simp only [mul_div_cancel_left₀ _ (mul_ne_zero hn Complex.I_ne_zero),
    mul_div_mul_right _ _ Complex.I_ne_zero] at ht
  exact ht

theorem ratio_limit {w : ℂ} {x y : ℝ} (h : Band x y) (hw : 0 < w.re) :
    Tendsto (fun n => sprodN y w n / sprodN x w n) atTop (𝓝 (sf y w / sf x w)) :=
  (prod_limit hw h.ypos).div (prod_limit hw h.pos)
    (div_ne_zero (sh_ne h.pos hw) (arg_ne hw h.pos))

theorem pair_sf {w : ℂ} {x y : ℝ} (h : Band x y) (hw : 0 < w.re) :
    pair x y w = (y:ℂ)/x * (sf y w / sf x w) := by
  have hx := Complex.ofReal_ne_zero.mpr h.pos.ne'
  have hy := Complex.ofReal_ne_zero.mpr h.ypos.ne'
  have hn : w ≠ 0 := by intro e; simp [e] at hw
  have hs := sh_ne h.pos hw
  unfold pair sf
  field_simp

end Narayana.Arc
