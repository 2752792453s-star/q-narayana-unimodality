module

public import Narayana.CoreArea

@[expose] public section

noncomputable section
namespace Narayana.Wing
open Finset Real MeasureTheory Arc
open scoped Topology

/-! Integrating the Gaussian estimate outside the positive subinterval. -/
variable {m a b : ℕ} {u M W w t c β z A g : ℝ}

def bulb (β W t : ℝ) := Real.exp (-(β*W)*t^2/2)
def shoulder (β W t : ℝ) := β*W*t*bulb β W t

theorem shoulder_integral (β W l q : ℝ) :
    (∫ t in l..q, shoulder β W t) ≤ bulb β W l := by
  have hc : Continuous (shoulder β W) := by unfold shoulder bulb; fun_prop
  have hd (t : ℝ) : HasDerivAt (fun s => -bulb β W s) (shoulder β W t) t := by
    convert! (((((hasDerivAt_id' t).fun_pow 2).const_mul (-(β*W))).div_const 2).exp).neg using 1
    norm_num [shoulder,bulb]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun s => -bulb β W s)
    (fun t _ => hd t) (hc.intervalIntegrable _ _)]
  linarith [show 0 < bulb β W q from Real.exp_pos _]

theorem low_by_norm {x : ℂ} {L : ℝ} (hn : ‖x‖ ≤ L) : -L ≤ x.re :=
  (abs_le.mp ((Complex.abs_re_le_norm x).trans hn)).1

theorem shoulder_point (hw : 0 < W) (hc : 0 < c) (hb : 0 < β) (hA : 0 ≤ A)
    (ht : c/√W ≤ t) :
    √W*A*bulb β W t ≤ (A/(β*c))*shoulder β W t := by
  have hr := Real.sqrt_pos.mpr hw
  have h₁ := (div_le_iff₀ hr).mp ht
  have h₂ := mul_le_mul_of_nonneg_right h₁ hr.le
  rw [mul_assoc t,Real.mul_self_sqrt hw.le] at h₂
  unfold shoulder
  rw [← mul_assoc (A/(β*c))]
  apply mul_le_mul_of_nonneg_right _ (show 0 ≤ bulb β W t from (Real.exp_pos _).le)
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right h₂ hA]

theorem Control.after {G : ℝ} (h : Control m a b u W) (hm : 21 ≤ M)
    (hf : Continuous (pathValue m a b u M))
    (he : ∀ t, 0 ≤ t → t ≤ z → β*W*t^2 ≤ 2*fall m a b u t)
    (hc : 0 < c) (hb : 0 < β) (hA : 0 ≤ A) (hv : 1+z^2 ≤ A^2)
    (ht : c/√W ≤ z) (hh : G ≤ area (pathValue m a b u M) W 0 (c/√W))
    (hroom : A/(β*c)*Real.exp (-(β*c^2)/2) ≤ G-g) :
    g ≤ area (pathValue m a b u M) W 0 z := by
  have hp := h.pos
  have hr := h.root
  let K := A/(β*c)
  have hk : 0 ≤ K := by unfold K; positivity
  let F := pathValue m a b u M
  have h₁ : Continuous (fun t => (-K)*shoulder β W t) := by unfold shoulder bulb; fun_prop
  have h₂ : Continuous (fun t => √W*(F t).re) := continuous_const.mul (Complex.continuous_re.comp hf)
  have hp' : (∫ t in c/√W..z, (-K)*shoulder β W t) ≤ area F W (c/√W) z := by
    apply intervalIntegral.integral_mono_on ht (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _)
    intro t hte
    have ht₀ : 0 ≤ t := (show 0 ≤ c/√W by positivity).trans hte.1
    have hn : ‖amp M t‖ ≤ A := le_of_sq_le_sq ((amp_sq (by linarith : 0 < M) t).trans
      ((add_le_add_right (pow_le_pow_left₀ ht₀ hte.2 2) _).trans hv)) hA
    have hl : ‖F t‖ ≤ A * bulb β W t := by
      rw [path_norm]
      exact mul_le_mul hn (Real.exp_le_exp.mpr (by linarith [he t ht₀ hte.2])) (Real.exp_pos _).le hA
    have hx := shoulder_point hp hc hb hA hte.1
    change √W*A*bulb β W t ≤ K*shoulder β W t at hx
    linarith [mul_le_mul_of_nonneg_left (low_by_norm hl) hr.le]
  rw [intervalIntegral.integral_const_mul] at hp'
  have h₃ := mul_le_mul_of_nonneg_left (shoulder_integral β W (c/√W) z) hk
  rw [show bulb β W (c/√W) = Real.exp (-(β*c^2)/2) by
    unfold bulb; rw [div_pow,Real.sq_sqrt hp.le]; congr 1; field_simp] at h₃
  have h₄ : K*(∫ t in c/√W..z, shoulder β W t) ≤ G-g := h₃.trans hroom
  rw [← area_add hf W 0 (c/√W)]
  unfold F at hp'
  linarith

structure Setting (w c β z A g : ℝ) : Prop where
  size : 216 ≤ w
  cut : 2 ≤ c
  beta : 0 < β
  endp : 0 ≤ z
  short : z ≤ 1
  inside : c^2 ≤ z^2*w
  good : 0 ≤ weight c w
  an : 0 ≤ A
  norm : 1+z^2 ≤ A^2
  room : A/(β*c)*Real.exp (-(β*c^2)/2) ≤ 1.16-g

theorem Setting.gain (v : Setting w c β z A g)
    (h : Control m a b u W) (hw : w ≤ W) (hm : 21 ≤ M)
    (hf : Continuous (pathValue m a b u M))
    (he : ∀ t, 0 ≤ t → t ≤ z → β*W*t^2 ≤ 2*fall m a b u t) :
    g ≤ area (pathValue m a b u M) W 0 z := by
  have hp := h.pos
  have hc : 0 < c := by linarith [v.cut]
  have hr := h.root
  have hb := v.beta
  have hA := v.an
  have ht : c/√W ≤ z := by
    rw [div_le_iff₀ hr]
    apply le_of_sq_le_sq _ (mul_nonneg v.endp hr.le)
    rw [mul_pow,Real.sq_sqrt hp.le]
    exact v.inside.trans (mul_le_mul_of_nonneg_left hw (sq_nonneg z))
  have hh := h.core hm hf v.size hw v.cut ((div_le_one hr).mp (ht.trans v.short)) v.good
  exact h.after hm hf he hc hb hA v.norm ht hh v.room

end Narayana.Wing
