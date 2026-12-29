module

public import Narayana.RationalPart

@[expose] public section

noncomputable section
namespace Narayana.Arc
open Finset Real MeasureTheory
open scoped Topology

/-! Real and imaginary components of the centered log on path 1. -/

def xr (u t z : ℝ) := ψr (pt u t) z - axisLog u z
def yi (u t z : ℝ) := ψi (pt u t) z - t*slope u z

theorem sq_pt (u t : ℝ) : (pt u t)^2 = pt (u^2-t^2) (2*u*t) := by
  apply Complex.ext <;> simp only [sq,Complex.mul_re,Complex.mul_im,pt_re,pt_im]
  ring

theorem norm_factor (u t z : ℝ) : Complex.normSq (factor (pt u t) z) =
    denom (z*u^2) (z*t^2) := by
  rw [Complex.normSq_apply,factor,sq_pt,Complex.add_re,Complex.add_im,
    Complex.re_ofReal_mul,Complex.im_ofReal_mul,pt_re,pt_im,Complex.one_re,Complex.one_im,denom]
  ring

theorem ψr_pt (u t z : ℝ) : ψr (pt u t) z =
    (u^2-t^2+z*(u^2+t^2)^2) / denom (z*u^2) (z*t^2) := by
  rw [ψr,ψ,Complex.div_re,norm_factor,← add_div,factor,sq_pt,Complex.add_re,
    Complex.add_im,Complex.re_ofReal_mul,Complex.im_ofReal_mul,pt_re,pt_im,
    Complex.one_re,Complex.one_im]
  congr 1
  ring

theorem ψi_pt (u t z : ℝ) : ψi (pt u t) z =
    2*u*t / denom (z*u^2) (z*t^2) := by
  rw [ψi,ψ,Complex.div_im,norm_factor,← sub_div,factor,sq_pt,Complex.add_re,
    Complex.add_im,Complex.re_ofReal_mul,Complex.im_ofReal_mul,pt_re,pt_im,
    Complex.one_re,Complex.one_im]
  congr 1
  ring

theorem xr_eq {u t z : ℝ} (h : Box (z*u^2) (z*t^2)) :
    xr u t z = -(t^2)*rfun (z*u^2) (z*t^2) := by
  have hd := h.pos
  have hp := h.p0
  rw [xr,ψr_pt,axisLog,rfun]
  have hp' : 0 < 1+z*u^2 := by linarith
  rw [div_sub_div _ _ hd.ne' hp'.ne',← mul_div_assoc]
  congr 1
  · unfold denom; ring
  · exact mul_comm _ _

theorem yi_eq {u t z : ℝ} (h : Box (z*u^2) (z*t^2)) :
    yi u t z = 2*u*t^3*z*ifun (z*u^2) (z*t^2) := by
  have hd := h.pos
  have hp := h.p0
  rw [yi,ψi_pt,slope,ifun]
  have hp' : 0 < 1+z*u^2 := by linarith
  rw [← mul_div_assoc,← mul_div_assoc,div_sub_div _ _ hd.ne' (pow_ne_zero 2 hp'.ne')]
  congr 1
  unfold denom
  ring

structure Central (u t : ℝ) : Prop where
  u0 : 0 < u
  u1 : u ≤ 0.86
  t0 : 0 ≤ t
  t1 : t ≤ 1.6
  side : t ≤ 1.3 ∨ u ≤ 0.2

variable {u t z : ℝ} (h : Central u t)
include h

theorem Central.good : Safe (pt u t) := safe_pt h.t0 h.t1

theorem Central.cx : ContinuousOn (xr u t) window := h.good.cr.sub (cAxis u)

theorem Central.cy : ContinuousOn (yi u t) window :=
  h.good.ci.sub (continuousOn_const.mul (cSlope u))

theorem Central.box (hz : z ∈ window) : Box (z*u^2) (z*t^2) :=
  make_box hz h.u0.le h.u1 h.t0 h.t1 h.side

theorem Central.b (hz : z ∈ window) : 0 < 1-0.23*t^2 ∧ 1-0.23*t^2 ≤ 1-z*t^2 := by
  have h₁ := h.t0
  have h₂ := h.t1
  have hb : 0.23*t^2 ≤ 0.23*1.6^2 := by gcongr
  exact ⟨by linarith, sub_le_sub_left (mul_le_mul_of_nonneg_right hz.2 (sq_nonneg _)) _⟩

theorem Central.x_low (hz : z ∈ window) :
    -(t^2) / (1-0.23*t^2) ≤ xr u t z := by
  rw [xr_eq (h.box hz),neg_div,neg_mul,neg_le_neg_iff,div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left
    ((h.box hz).r_high.trans (one_div_le_one_div_of_le (h.b hz).1 (h.b hz).2)) (sq_nonneg _)

theorem Central.x_high (hz : z ∈ window) :
    xr u t z ≤ -(t^2) + (t^2*(6*u^2))*z := by
  rw [xr_eq (h.box hz),neg_mul]
  linarith [mul_le_mul_of_nonneg_left (h.box hz).r_low (sq_nonneg t)]

theorem Central.y_low (hz : z ∈ window) : 0 ≤ yi u t z := by
  have hu := h.u0
  have ht := h.t0
  have h₁ := hz.1
  rw [yi_eq (h.box hz)]
  exact mul_nonneg (by positivity) (h.box hz).i_low

theorem Central.y_high (hz : z ∈ window) :
    yi u t z ≤ 0 + (4*u*t^3/(1-0.23*t^2)^2)*z := by
  have hu := h.u0
  have ht := h.t0
  have h₁ := hz.1
  have hl := h.b hz
  rw [yi_eq (h.box hz)]
  have hh := (h.box hz).i_high.trans
    (div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hl.1)
      (pow_le_pow_left₀ hl.1.le hl.2 2))
  exact (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2*u*t^3*z)).trans_eq (by ring)

end Narayana.Arc
