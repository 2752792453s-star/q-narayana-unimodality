module

public import Narayana.MainArc
public import Narayana.TailBudget

@[expose] public section

noncomputable section
namespace Narayana.Arc
open Finset Real MeasureTheory
open scoped Topology

/-! Exact length estimates and addition of all four integrals. -/

structure Tail (N v u : ℝ) (f : ℂ → ℂ) : Prop where
  second : ∀ t ∈ Set.Icc 1.3 π, |(f (pt u t)).re| ≤ 0.025*u/√v
  third : ∀ s ∈ Set.Icc u 1, ‖f (pt s π)‖ ≤ 4*Real.exp (-0.17*N)
  fourth : ∀ t ∈ Set.Icc π (8*π), ‖f (pt 1 t)‖ ≤ 26*Real.exp (-0.215*N)
  remote : ∀ t ∈ Set.Icc (8*π) (π*N), ‖f (pt 1 t)‖ ≤ 2.01*N*Real.exp (-0.248*N)

theorem bound_leg {f : ℝ → ℝ} {a b M r : ℝ} (hab : a ≤ b)
    (hm : 0 ≤ M) (hl : b-a ≤ r) (h : ∀ t ∈ Set.Icc a b, |f t| ≤ M) :
    -(M*r) ≤ ∫ t in a..b, f t := by
  have hh : ‖∫ t in a..b, f t‖ ≤ M*|b-a| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    rw [Set.uIoc_of_le hab]
    intro t ht
    rw [Real.norm_eq_abs]
    exact h t ⟨ht.1.le,ht.2⟩
  rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hab)] at hh
  exact (abs_le.mp (hh.trans (mul_le_mul_of_nonneg_left hl hm))).1

theorem tail_sum {N v u : ℝ} {f : ℂ → ℂ} (p : Point N v u) (h : Tail N v u f)
    (hc : Continuous f) :
    vert f u 0 1.3 - 0.05*u/√v - budget N ≤ contour f N u := by
  have hu := p.pos
  have hn := p.np
  have h₂ : -(0.025*u/√v*2) ≤ vert f u 1.3 π :=
    bound_leg (by linarith [Real.pi_gt_three]) (by positivity)
      (by linarith [Real.pi_lt_d2]) h.second
  have h₃ : -(4*Real.exp (-0.17*N)*1) ≤ horiz f π u 1 :=
    bound_leg p.u1 (by positivity) (by linarith [p.pos])
      (fun s hs => (Complex.abs_im_le_norm _).trans (h.third s hs))
  have h₄ : -(26*Real.exp (-0.215*N)*(8*π)) ≤ vert f 1 π (8*π) :=
    bound_leg (by linarith [Real.pi_pos]) (by positivity)
      (by linarith [Real.pi_pos]) (fun t ht => (Complex.abs_re_le_norm _).trans (h.fourth t ht))
  have h₅ : -(2.01*N*Real.exp (-0.248*N)*(π*N)) ≤ vert f 1 (8*π) (π*N) :=
    bound_leg (by nlinarith [p.big,Real.pi_pos]) (by positivity)
      (by linarith [Real.pi_pos]) (fun t ht => (Complex.abs_re_le_norm _).trans (h.remote t ht))
  have cf : Continuous (fun t => (f (pt 1 t)).re) := Complex.continuous_re.comp (hc.comp (pt_cont_v 1))
  have he : vert f 1 π (8*π) + vert f 1 (8*π) (π*N) = vert f 1 π (π*N) :=
    intervalIntegral.integral_add_adjacent_intervals (cf.intervalIntegrable π (8*π))
      (cf.intervalIntegrable (8*π) (π*N))
  unfold contour budget
  rw [div_eq_mul_inv] at h₂ ⊢
  linarith only [h₂,h₃,h₄,h₅,he]

theorem contour_pos {N u v d : ℝ} {M : Average} {H : ℂ → ℂ}
    (p : Point N v u) (m : Mix M v) (hm : Models H M) (he : tilt M u = d)
    (hc : Continuous (kernel N u d H)) (ht : Tail N v u (kernel N u d H)) :
    0 < contour (kernel N u d H) N u := by
  have hu := p.pos
  have hv := p.vp
  have hlt : 0.1*u/√v < 0.18*u/√v := by gcongr; norm_num
  have h := main_integral p m hm he hc
  refine lt_of_lt_of_le ?_ (tail_sum p ht hc)
  have hb := budget_small p
  rw [div_eq_mul_inv] at hb h hlt ⊢
  rw [div_eq_mul_inv] at hlt
  linarith only [h,hb,hlt]

end Narayana.Arc
