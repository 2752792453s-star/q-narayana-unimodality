module

public import Narayana.LocalBounds
public import Narayana.SmallArguments

@[expose] public section

noncomputable section
namespace Narayana.Arc
open Finset Real MeasureTheory
open scoped Topology

/-! Pointwise real-part bounds on the first leg, retaining a factor u.
No absolute-value error of order independent of u is used. -/

variable {N u v t : ℝ} (p : Point N v u)
include p

theorem Point.np : 0 < N := by linarith [p.big]
theorem Point.vp : 0 < v := by linarith [p.vmin]
theorem Point.u1 : u ≤ 1 := by linarith [p.small]

theorem Point.re_pref (ht : 0 ≤ t) (ht' : t ≤ 1.6) :
    0.99*u ≤ (pref N (pt u t)).re ∧ (pref N (pt u t)).re ≤ 1.01*u := by
  have hu := p.pos
  obtain ⟨hl,hh⟩ := pref_sinh p.big hu.le p.u1
  obtain ⟨ht₀,ht₁⟩ := small_arg p.big ht ht'
  have hc : 0.99 ≤ cos (t/(2*N)) := by
    linarith [pow_le_pow_left₀ ht₀ ht₁ 2,Real.one_sub_sq_div_two_le_cos (x:=t/(2*N))]
  rw [pref_pt,sinh_pt,← Complex.ofReal_ofNat (n:=2),← Complex.ofReal_mul,
      Complex.re_ofReal_mul,pt_re,← mul_assoc]
  constructor
  · rw [mul_comm (0.99:ℝ)]
    exact mul_le_mul hl hc (by norm_num) (hu.le.trans hl)
  · exact (mul_le_of_le_one_right (hu.le.trans hl) (Real.cos_le_one _)).trans (by linarith)

theorem Point.im_pref (ht : 0 ≤ t) :
    |(pref N (pt u t)).im| ≤ 1.01*t := by
  have hn := p.np
  have h₂ : 0 < 2*N := by positivity
  have h₃ := small_arg p.big p.pos.le (le_trans p.u1 (by norm_num))
  rw [pref_pt,sinh_pt,← Complex.ofReal_ofNat (n:=2),← Complex.ofReal_mul,
      Complex.im_ofReal_mul,pt_im,abs_mul,abs_of_pos h₂,abs_mul,
      abs_of_pos (Real.cosh_pos _),mul_left_comm]
  have hb : 2*N*|sin (t/(2*N))| ≤ t := by
    exact (mul_le_mul_of_nonneg_left Real.abs_sin_le_abs h₂.le).trans_eq
      (by rw [abs_of_nonneg (div_nonneg ht h₂.le),mul_div_cancel₀ _ h₂.ne'])
  exact mul_le_mul ((cosh_small h₃.1 h₃.2).trans (by norm_num)) hb (by positivity) (by norm_num)

omit p in
theorem pref_exp (z : ℂ) (x y : ℝ) :
    (z*Complex.exp (pt x y)).re = Real.exp x * (z.re*cos y-z.im*sin y) := by
  rw [Complex.mul_re,Complex.exp_re,Complex.exp_im,pt_re,pt_im]
  ring

theorem trig_minor (ht : 0 ≤ t) (ht' : t ≤ 1.6) {y : ℝ} (hy : 0 ≤ y) :
    0.99*u - 0.51*u*y^2 - 1.01*t*y ≤
      (pref N (pt u t)).re*cos y - (pref N (pt u t)).im*sin y := by
  have hu := p.pos
  obtain ⟨hl,hh⟩ := p.re_pref ht ht'
  have hr := mul_le_mul_of_nonneg_left (Real.one_sub_sq_div_two_le_cos (x:=y))
    (show 0 ≤ (pref N (pt u t)).re by linarith)
  have hi : (pref N (pt u t)).im*sin y ≤ 1.01*t*y := by
    refine le_trans (le_abs_self _) ?_
    rw [abs_mul]
    exact mul_le_mul (p.im_pref ht) (Real.abs_sin_le_abs.trans_eq (abs_of_nonneg hy))
      (abs_nonneg _) (by positivity)
  linarith [mul_le_mul_of_nonneg_right (show (pref N (pt u t)).re ≤ 1.02*u by linarith) (sq_nonneg y)]

theorem trig_abs (ht : 0 ≤ t) (ht' : t ≤ 1.6) {y : ℝ} (hy : 0 ≤ y) :
    |(pref N (pt u t)).re*cos y - (pref N (pt u t)).im*sin y| ≤
    1.01*u + 1.01*t*y := by
  have hu := p.pos
  obtain ⟨hl,hh⟩ := p.re_pref ht ht'
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_of_nonneg (show 0 ≤ (pref N (pt u t)).re by linarith)]
    exact (mul_le_of_le_one_right (by linarith) (Real.abs_cos_le_one _)).trans hh
  · rw [abs_mul]
    exact mul_le_mul (p.im_pref ht) (Real.abs_sin_le_abs.trans_eq (abs_of_nonneg hy))
      (abs_nonneg _) (by positivity)

def gauss (v : ℝ) (n : ℕ) (t : ℝ) := t^n * Real.exp (-0.315*v*t^2)
def cost (v t : ℝ) :=
  (0.51*0.25^2*v^2) * gauss v 6 t + (0.30*v)*gauss v 4 t

variable {M : Average} {H : ℂ → ℂ} {d : ℝ} (m : Mix M v) (hm : Models H M)
  (he : tilt M u = d)
include m hm he

theorem inner_gain (ht : 0 ≤ t) (ht' : t ≤ 1) :
    u * (0.99 * Real.exp (realX M u t)) ≤
    (kernel N u d H (pt u t)).re + u * cost v t := by
  have hu := p.pos
  have hv := p.vp
  have h : Central u t := ⟨hu,p.small.le,ht,by linarith,Or.inl (by linarith)⟩
  obtain ⟨ex,ey⟩ := XY_inner m h hv.le ht'
  have hy := imagY_low m h
  have hy' := ey.trans (show 0.29*u*v*t^3 ≤ 0.25*v*t^3 by
    have := mul_le_mul_of_nonneg_right p.small.le (show 0 ≤ 0.29*v*t^3 by positivity)
    linarith)
  let y := imagY M u t
  let E := Real.exp (realX M u t)
  have h₁ : (0.51*u*y^2 + 1.01*t*y) ≤ u*(0.51*0.25^2*v^2*t^6+0.30*v*t^4) := by
    have ha := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy hy' 2) (show 0 ≤ 0.51*u by positivity)
    have hb := mul_le_mul_of_nonneg_left ey (show 0 ≤ 1.01*t by positivity)
    unfold y
    linarith [show 0 ≤ u*v*t^4 by positivity]
  have h₂ : E * (0.51*u*y^2 + 1.01*t*y) ≤ u * cost v t := by
    have hn : 0 ≤ y := hy
    refine (mul_le_mul (Real.exp_le_exp.mpr ex) h₁ (by positivity) (Real.exp_pos _).le).trans_eq ?_
    unfold cost gauss
    ring
  rw [kernel_pt m h hm he,pref_exp]
  have h₃ := mul_le_mul_of_nonneg_left (trig_minor p ht h.t1 hy) (Real.exp_pos (realX M u t)).le
  unfold E y at h₂
  linarith

theorem edge_loss (ht : 1 ≤ t) (ht' : t ≤ 1.3) :
    |(kernel N u d H (pt u t)).re| ≤
      u * (1.01 + 1.31*v) * Real.exp (-0.315*v*t^2) := by
  have hu := p.pos
  have hv := p.vp
  have h : Central u t := ⟨hu,p.small.le,by linarith,by linarith,Or.inl ht'⟩
  obtain ⟨ex,ey⟩ := XY_edge m h hv.le ht'
  have hy := imagY_low m h
  rw [kernel_pt m h hm he,pref_exp,abs_mul,abs_of_pos (Real.exp_pos _),mul_comm]
  refine mul_le_mul ((trig_abs p h.t0 h.t1 hy).trans ?_) (Real.exp_le_exp.mpr ex)
    (Real.exp_pos _).le (by positivity)
  have h₁ := mul_le_mul_of_nonneg_left ey (by linarith : 0 ≤ 1.01*t)
  have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h.t0 ht' 4)
    (show 0 ≤ u*v by positivity)
  linarith [show 0 ≤ u*v by positivity]

theorem narrow_loss (ht : 1.3 ≤ t) (ht' : t ≤ 1.6) (hu' : u ≤ 0.2) :
    |(kernel N u d H (pt u t)).re| ≤
      u * (1.01 + 6.7*v) * Real.exp (-0.82*v) := by
  have hu := p.pos
  have hv := p.vp
  have h : Central u t := ⟨hu,p.small.le,by linarith,ht',Or.inr hu'⟩
  have ex := realX_le (c:=0.49) m h hv.le (by linarith [pow_le_pow_left₀ hu.le hu' 2])
  have ex' : realX M u t ≤ -0.82*v := by
    linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) ht 2) hv.le]
  have ey := imagY_le (c:=1) m h hv.le (by
    have h₂ := pow_le_pow_left₀ h.t0 ht' 2
    linarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.411) (show 0.411 ≤ 1-0.23*t^2 by linarith) 2])
  have hy := imagY_low m h
  rw [kernel_pt m h hm he,pref_exp,abs_mul,abs_of_pos (Real.exp_pos _),mul_comm]
  refine mul_le_mul ((trig_abs p h.t0 ht' hy).trans ?_) (Real.exp_le_exp.mpr ex')
    (Real.exp_pos _).le (by positivity)
  have h₁ := mul_le_mul_of_nonneg_left ey (by linarith : 0 ≤ 1.01*t)
  have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h.t0 ht' 4)
    (show 0 ≤ u*v by positivity)
  linarith [show 0 ≤ u*v by positivity]

end Narayana.Arc
