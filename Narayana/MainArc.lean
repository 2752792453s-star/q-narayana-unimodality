module

public import Narayana.Moments
public import Narayana.Edge

@[expose] public section

noncomputable section
namespace Narayana.Arc
open Finset Real MeasureTheory
open scoped Topology

/-! Path 1 gives a positive contribution bounded away from zero
in units of u / √v. No continuity of a chosen argument is assumed. -/

theorem inner_length {v : ℝ} (hv : 18 ≤ v) : 0 ≤ 1/√v ∧ 1/√v ≤ 1 := by
  have h : 1 ≤ √v := by rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
  exact ⟨by positivity, (div_le_one (by linarith)).mpr h⟩

theorem inner_square {v t : ℝ} (hv : 18 ≤ v) (ht : t ∈ Set.Icc 0 (1/√v)) :
    v*t^2 ≤ 1 := by
  have hv' : 0 < v := by linarith
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1 ht.2 2) hv'.le).trans_eq ?_
  rw [div_pow,one_pow,Real.sq_sqrt hv'.le,mul_div_cancel₀ _ hv'.ne']

theorem keep_integral {f : ℝ → ℝ} {r c : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hf : Continuous f) (hlo : ∀ t ∈ Set.Icc 0 r, c ≤ f t)
    (hn : ∀ t ∈ Set.Icc r 1, 0 ≤ f t) : r*c ≤ ∫ t in (0:ℝ)..1, f t := by
  have hl := intervalIntegral.integral_mono_on hr
    (intervalIntegrable_const (c:=c)) (hf.intervalIntegrable _ _ (μ:=volume)) hlo
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at hl
  have hh := intervalIntegral.integral_nonneg (μ:=volume) hr' hn
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable 0 r)
    (hf.intervalIntegrable r 1)]
  exact le_add_of_le_of_nonneg hl hh

variable {N u v d : ℝ} {M : Average} {H : ℂ → ℂ}
  (p : Point N v u) (m : Mix M v) (hm : Models H M) (he : tilt M u = d)
  (hc : Continuous (kernel N u d H))
include p m hm he hc

theorem inner_integral :
    0.22*u/√v ≤ vert (kernel N u d H) u 0 1 := by
  let f := fun t => (kernel N u d H (pt u t)).re
  have cf : Continuous f := Complex.continuous_re.comp (hc.comp (pt_cont_v u))
  have cg : Continuous (fun t => u*cost v t) := continuous_const.mul (cCost v)
  have hu := p.pos
  have hv := p.vp
  obtain ⟨h₀,h₁⟩ := inner_length p.vmin
  have hi : 1/√v*(u*0.59) ≤ ∫ t in (0:ℝ)..1, f t + u*cost v t := by
    apply keep_integral h₀ h₁ (cf.add cg)
    · intro t ht
      have ht' := ht.2.trans h₁
      have h : Central u t := ⟨hu,p.small.le,ht.1,by linarith,Or.inl (by linarith)⟩
      have hx := X_close m h p.vmin (inner_square p.vmin ht)
      exact le_trans (mul_le_mul_of_nonneg_left (central_const.trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hx) (by norm_num))) hu.le)
        (inner_gain p m hm he ht.1 ht')
    · intro t ht
      exact le_trans (by positivity) (inner_gain p m hm he (h₀.trans ht.1) ht.2)
  rw [intervalIntegral.integral_add (cf.intervalIntegrable _ _) (cg.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul] at hi
  have hcost : (∫ t in (0:ℝ)..1, cost v t) ≤ 0.37/√v := by
    refine (cost_integral hv).trans ?_
    rw [div_mul_eq_div_div]
    exact div_le_div_of_nonneg_right ((div_le_iff₀ hv).mpr (by linarith [p.vmin])) (by positivity)
  change 0.22*u/√v ≤ ∫ t in (0:ℝ)..1, f t
  rw [div_eq_mul_inv] at hi hcost ⊢
  linarith [mul_le_mul_of_nonneg_left hcost hu.le]

theorem main_integral :
    0.18*u/√v ≤ vert (kernel N u d H) u 0 1.3 := by
  have cf : Continuous (fun t => (kernel N u d H (pt u t)).re) := Complex.continuous_re.comp (hc.comp (pt_cont_v u))
  have ha := inner_integral p m hm he hc
  have hb := edge_integral p m hm he hc
  unfold vert at ha hb ⊢
  rw [← intervalIntegral.integral_add_adjacent_intervals (cf.intervalIntegrable 0 1)
    (cf.intervalIntegrable 1 1.3)]
  have hu := p.pos
  have hv := p.vp
  refine le_trans ?_ (add_le_add ha hb)
  rw [← add_div,div_le_div_iff_of_pos_right (by positivity)]
  linarith

end Narayana.Arc
