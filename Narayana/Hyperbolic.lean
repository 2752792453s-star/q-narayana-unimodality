module

public import Narayana.Normalize
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

@[expose] public section

noncomputable section
namespace Narayana.Arc
open Finset Real MeasureTheory
open scoped Topology

/-! Elementary hyperbolic identities for the product representation. -/

def sh (x : ℝ) (w : ℂ) := Complex.sinh (x*w/2)
def pair (x y : ℝ) (w : ℂ) := sh y w / sh x w

theorem sinh_pt (s t : ℝ) : Complex.sinh (pt s t) =
    pt (sinh s * cos t) (cosh s * sin t) := by
  rw [pt,Complex.sinh_add,Complex.cosh_mul_I,Complex.sinh_mul_I,pt]
  push_cast
  ring

theorem norm_sinh_pt (s t : ℝ) :
    ‖Complex.sinh (pt s t)‖^2 = sinh s ^ 2 + sin t ^ 2 := by
  rw [sinh_pt,Complex.sq_norm,Complex.normSq_apply,pt_re,pt_im,← sq,← sq,
    mul_pow,mul_pow,Real.cosh_sq]
  linear_combination sinh s ^ 2 * Real.sin_sq_add_cos_sq t

theorem sh_pt (x s t : ℝ) : sh x (pt s t) =
    Complex.sinh (pt (s*x/2) (t*x/2)) := by
  unfold sh pt
  push_cast
  congr 1
  ring

theorem sh_ne {x : ℝ} {w : ℂ} (hx : 0 < x) (hw : 0 < w.re) : sh x w ≠ 0 := by
  have h : 0 < sinh (w.re*x/2) := Real.sinh_pos_iff.mpr (by positivity)
  have he : pt w.re w.im = w := Complex.re_add_im _
  have hp : 0 < ‖sh x (pt w.re w.im)‖^2 := by
    rw [sh_pt,norm_sinh_pt]
    exact add_pos_of_pos_of_nonneg (sq_pos_of_pos h) (sq_nonneg _)
  rw [he] at hp
  intro hz
  simp [hz] at hp

theorem sh_axis (s x : ℝ) : sh x s = (sinh (s*x/2) : ℂ) := by
  rw [sh,Complex.ofReal_sinh]
  push_cast
  congr 1
  ring

theorem pair_ne {x y : ℝ} {w : ℂ} (hx : 0 < x) (hy : 0 < y) (hw : 0 < w.re) :
    pair x y w ≠ 0 := div_ne_zero (sh_ne hy hw) (sh_ne hx hw)

theorem pair_chain {x y z : ℝ} {w : ℂ} (hy : 0 < y) (hw : 0 < w.re) :
    pair x y w * pair y z w = pair x z w := by
  rw [pair,pair,pair]
  have hn := sh_ne hy hw
  rw [div_mul_div_comm,mul_comm (sh y w),mul_div_mul_right _ _ hn]

def qPair (N : ℝ) (l r : ℕ) (w : ℂ) :=
  pair ((l:ℝ)/N) ((r:ℝ)/N) w

theorem ev_d (N : ℝ) (i : ℕ) (w : ℂ) :
    ev (qAt N w) (d i) = 1 - Complex.exp (-(i:ℂ)*w/N) := by
  rw [d,map_sub,map_one,map_pow,ev_X,qAt,← Complex.exp_natCast_mul]
  congr 2
  ring

theorem sh_ev (N : ℝ) (i : ℕ) (w : ℂ) :
    sh ((i:ℝ)/N) w = Complex.exp ((i:ℂ)*w/(2*N)) * ev (qAt N w) (d i) / 2 := by
  have e : ((i:ℝ)/N : ℝ) * w / (2:ℂ) = (i:ℂ)*w/(2*N) := by push_cast; ring
  rw [sh,e,Complex.sinh,ev_d,mul_sub,mul_one,← Complex.exp_add]
  congr 3
  ring

theorem ev_d_ne {N : ℝ} {w : ℂ} (hN : 0 < N) (hw : 0 < w.re)
    {i : ℕ} (hi : 0 < i) : ev (qAt N w) (d i) ≠ 0 := by
  intro he
  have hn := sh_ne (show 0 < (i:ℝ)/N by positivity) hw
  rw [sh_ev,he, mul_zero,zero_div] at hn
  contradiction

theorem qPair_eq (N : ℝ) (r l : ℕ) (w : ℂ) :
    qPair N l (r+l) w = Complex.exp ((r:ℂ)*w/(2*N)) *
      (ev (qAt N w) (d (r+l)) / ev (qAt N w) (d l)) := by
  rw [qPair,pair,sh_ev,sh_ev,div_div_div_cancel_right₀ (by norm_num : (2:ℂ) ≠ 0),
    mul_div_mul_comm,← Complex.exp_sub]
  push_cast
  congr 2
  ring

end Narayana.Arc
