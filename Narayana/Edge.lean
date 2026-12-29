module

public import Narayana.Pointwise
public import Narayana.Exponential

@[expose] public section

noncomputable section
namespace Narayana.Arc
open Finset Real MeasureTheory
open scoped Topology

/-! The end of path 1, from height 1 to 1.3. -/

theorem edge_total (v : ℝ) :
    0.63*v * (∫ t in (1:ℝ)..1.3, t * Real.exp (-0.315*v*t^2)) ≤ Real.exp (-0.315*v) := by
  let g := fun t : ℝ => Real.exp (-0.315*v*t^2)
  have hd (t : ℝ) : HasDerivAt g ((-0.63*v)*(t*g t)) t := by
    have h := (((hasDerivAt_id' t).fun_pow 2).const_mul (-0.315*v)).exp
    unfold g
    convert h using 1
    norm_num
    ring
  have hc : Continuous (fun t => (-0.63*v)*(t*g t)) := by unfold g; fun_prop
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a:=(1:ℝ)) (b:=1.3) (f:=g) (f':=fun t => (-0.63*v)*(t*g t))
    (fun t _ => hd t) (hc.intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at he
  have he1 : g 1 = Real.exp (-0.315*v) := by simp [g]
  have hp : 0 < g 1.3 := Real.exp_pos _
  change 0.63*v * (∫ t in (1:ℝ)..1.3, t * g t) ≤ _
  linarith

theorem exp_control {v : ℝ} (hv : 18 ≤ v) :
    √v * Real.exp (-0.315*v) ≤ 4.25*0.00345 := by
  have h₁ : √v ≤ 4.25*(0.315*(v-18)+1) := by
    rw [Real.sqrt_le_iff]
    constructor
    · linarith
    · nlinarith [sq_nonneg (v-18)]
  calc
    _ ≤ 4.25 * Real.exp (0.315*(v-18)) * Real.exp (-0.315*v) :=
      mul_le_mul_of_nonneg_right (h₁.trans (mul_le_mul_of_nonneg_left
        (Real.add_one_le_exp _) (by norm_num))) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [mul_assoc,← Real.exp_add,show 0.315*(v-18)+ -0.315*v = -0.315*18 by ring]
      exact mul_le_mul_of_nonneg_left (by apply exp_hi 6 <;> norm_num [taylor]) (by norm_num)

theorem edge_small {v : ℝ} (hv : 18 ≤ v) :
    (1.01+1.31*v) * (∫ t in (1:ℝ)..1.3, t*Real.exp (-0.315*v*t^2)) ≤ 0.034/√v := by
  have hv' : 0 < v := by linarith
  have hs := Real.sqrt_pos_of_pos hv'
  let I := ∫ t in (1:ℝ)..1.3, t*Real.exp (-0.315*v*t^2)
  have hi : 0 ≤ I := intervalIntegral.integral_nonneg (by norm_num)
    (fun t ht => mul_nonneg (by linarith [ht.1]) (Real.exp_pos _).le)
  have hp : √v*(0.63*v*I) ≤ 4.25*0.00345 :=
    (mul_le_mul_of_nonneg_left (edge_total v) hs.le).trans (exp_control hv)
  change (1.01+1.31*v)*I ≤ _
  rw [le_div_iff₀ hs]
  linarith [mul_le_mul_of_nonneg_right (show 1.01+1.31*v ≤ 1.37*v by linarith)
    (show 0 ≤ I*√v by positivity)]

theorem edge_integral {N v u d : ℝ} {M : Average} {H : ℂ → ℂ}
    (p : Point N v u) (m : Mix M v) (hm : Models H M) (he : tilt M u = d)
    (hc : Continuous (kernel N u d H)) :
    -0.034*u/√v ≤ vert (kernel N u d H) u 1 1.3 := by
  let q := fun t : ℝ => t*Real.exp (-0.315*v*t^2)
  let A := u * (1.01 + 1.31*v)
  have hu := p.pos
  have hv := p.vp
  have hA : 0 ≤ A := by unfold A; positivity
  have cf : Continuous (fun t => (kernel N u d H (pt u t)).re) :=
    Complex.continuous_re.comp (hc.comp (pt_cont_v u))
  have cg : Continuous (fun t => -(A*q t)) := by unfold q; fun_prop
  have hl : (∫ t in (1:ℝ)..1.3, -(A*q t)) ≤ vert (kernel N u d H) u 1 1.3 := by
    apply intervalIntegral.integral_mono_on (by norm_num) (cg.intervalIntegrable _ _)
      (cf.intervalIntegrable _ _)
    intro t ht
    have h := (abs_le.mp (edge_loss p m hm he ht.1 ht.2)).1
    exact (neg_le_neg (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (Real.exp_pos _).le ht.1) hA :
      u*(1.01+1.31*v)*Real.exp (-0.315*v*t^2) ≤ A*q t)).trans h
  rw [intervalIntegral.integral_neg,intervalIntegral.integral_const_mul] at hl
  have hz : (1.01+1.31*v)*(∫ t in (1:ℝ)..1.3, q t) ≤ 0.034/√v := edge_small p.vmin
  unfold A at hl
  have hh := neg_le_neg (mul_le_mul_of_nonneg_left hz hu.le)
  rw [← mul_assoc] at hh
  exact le_trans (by apply le_of_eq; ring) (hh.trans hl)

end Narayana.Arc
