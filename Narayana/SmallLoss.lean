module

public import Narayana.SmallSums
public import Narayana.Bands
public import Narayana.Attenuation

@[expose] public section

noncomputable section
namespace Narayana.Wing
open Finset Real MeasureTheory Arc
open scoped Topology

/-! For 0.86 ≤ u ≤ 2, cancellation is quantified using
the true difference of the two second cumulants. -/

structure Close (m a b : ℕ) (u M : ℝ) : Prop extends Scale m a b u M where
  high : u ≤ 2

def spread (m a b : ℕ) (u : ℝ) := totalY m a b u - totalX m b u

theorem spread_eq (m a b : ℕ) (u : ℝ) : spread m a b u = bracket m a b u f₂ := by
  rw [spread,totalY,totalX,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold defect
  ring

variable {m a b : ℕ} {u M t z c : ℝ} (h : Close m a b u M)
include h

theorem Close.usq : 0.86^2 ≤ u^2 ∧ u^2 ≤ 4 := by
  constructor <;> nlinarith [h.low,h.high]

theorem Close.weight_min : 12 ≤ totalY m a b u := by
  refine le_trans ?_ h.toScale.totalY_lower
  rw [le_div_iff₀ (by positivity)]
  linarith [h.usq.1,mul_le_mul_of_nonneg_right h.toScale.toBase.mbig (sq_nonneg u)]

theorem Close.weight_high (hu : 1.2 ≤ u) : 20 ≤ totalY m a b u := by
  refine le_trans ?_ h.toScale.totalY_lower
  rw [le_div_iff₀ (by positivity)]
  linarith [pow_le_pow_left₀ (by norm_num) hu 2,
    mul_le_mul_of_nonneg_right h.toScale.toBase.mbig (sq_nonneg u)]

theorem Close.relative_aux {r : ℝ} (hr : r ≤ 0.85-0.05*u^2) :
    r*totalY m a b u ≤ spread m a b u := by
  rw [spread]
  have he : 0 ≤ totalY m a b u := by linarith [h.weight_min]
  linarith [h.toScale.cancel_ratio,mul_le_mul_of_nonneg_right hr he]

theorem Close.relative : 0.65*totalY m a b u ≤ spread m a b u :=
  h.relative_aux (by linarith [h.usq.2])

theorem Close.relative_low (hu : u ≤ 1.2) : 0.778*totalY m a b u ≤ spread m a b u :=
  h.relative_aux (by linarith [pow_le_pow_left₀ h.toScale.up.le hu 2])

theorem Close.absolute : 10 ≤ spread m a b u ∧ (1.2 ≤ u → 15 ≤ spread m a b u) := by
  have he : 0 ≤ 0.85-0.05*u^2 := by linarith [h.usq.2]
  have hv : (0.85-0.05*u^2)*(7/3*108*u^2)/(12+4*u^2) ≤ spread m a b u := by
    rw [mul_div_assoc]
    refine (mul_le_mul_of_nonneg_left (show _ ≤ totalY m a b u from ?_) he).trans ?_
    · refine le_trans ?_ h.toScale.totalY_lower
      have hh := h.toScale.toBase.mbig
      gcongr
    · exact h.relative_aux le_rfl
  constructor
  · refine le_trans ?_ hv
    rw [le_div_iff₀ (by positivity)]
    linarith [h.usq.1,mul_nonneg (sub_nonneg.mpr h.usq.1) (sub_nonneg.mpr h.usq.2)]
  intro hu
  have hs := pow_le_pow_left₀ (by norm_num) hu 2
  refine le_trans ?_ hv
  rw [le_div_iff₀ (by positivity)]
  linarith [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr h.usq.2)]

theorem Close.short {β ρ : ℝ} (hc : u ≤ c) (hr : 0 < ρ)
    (hs : ρ*totalY m a b u ≤ spread m a b u)
    (hb : 0 ≤ β) (hv : β*(1+0.36) ≤ ρ*(1-c^2*0.36/12))
    (ht : 0 ≤ t) (ht' : t ≤ 0.6) :
    β*totalY m a b u*t^2 ≤ 2*fall m a b u t := by
  have hh := h.toScale.toBase
  have hu := h.toScale.up
  have he : β*totalY m a b u*t^2 ≤ spread m a b u*damp t c := by
    have hp : 0 ≤ totalY m a b u := by linarith [h.weight_min]
    have ht₂ : t^2 ≤ 0.36 := by nlinarith
    have hq : β*t^2 ≤ ρ*damp t c := by
      rw [damp,← mul_div_assoc,le_div_iff₀ (by positivity)]
      have h₁ : β*(1+t^2) ≤ ρ*(1-c^2*t^2/12) := by
        linarith [mul_le_mul_of_nonneg_left ht₂ hb,
          mul_le_mul_of_nonneg_left ht₂ (show 0 ≤ ρ*c^2 by positivity)]
      linarith [mul_le_mul_of_nonneg_left h₁ (sq_nonneg t)]
    have hc' : 0 ≤ damp t c := by
      have hv' : 0 ≤ 1-c^2*t^2/12 := by
        have h₃ := mul_le_mul_of_nonneg_left ht₂ (sq_nonneg c)
        have h₄ : 0 ≤ ρ*(1-c^2*0.36/12) := le_trans (by positivity) hv
        linarith [nonneg_of_mul_nonneg_right h₄ hr]
      unfold damp
      positivity
    linarith [mul_le_mul_of_nonneg_right hq hp,mul_le_mul_of_nonneg_right hs hc']
  refine he.trans ?_
  rw [spread_eq,fall,bracket,bracket,sum_mul,mul_sum]
  refine sum_le_sum fun i hi => ?_
  have hx := hh.xpos hu hi
  have hx' := (hh.xle hu hi).trans hc
  have hy := hh.xy hu hi
  have hπ : xx m u i*t ≤ π := by
    nlinarith [Real.pi_gt_three,(hh.xle hu hi).trans h.high]
  exact (mul_le_mul_of_nonneg_left (damp_dec hx hx' t) (sub_nonneg.mpr (f₂_dec hx hy))).trans
    (pair_damp hx hy ht le_rfl hπ)

theorem Close.positive (hf : Continuous (pathValue m a b u M)) :
    0.56 ≤ area (pathValue m a b u M) (totalY m a b u) 0 0.6 := by
  have hc := h.toScale.toBase.close_control h.toScale.up h.weight_min
  have area0 {c : ℝ} (hc₀ : 1.5 ≤ c) (hw : c ≤ √(totalY m a b u)) (hv : 0 ≤ weight c (totalY m a b u)) :
      0.96 ≤ area (pathValue m a b u M) (totalY m a b u) 0 (c/√(totalY m a b u)) := by
    have h0 : 0 ≤ weight 1.5 12 := by norm_num [weight]
    have hi := hc.integrated h.wide hf (by norm_num : (0:ℝ) < 12)
      h.weight_min (d:=1.5) (by norm_num) (γ:=0.62) (by norm_num) (by norm_num)
      (by norm_num) le_rfl (by linarith) h0
    have hl : 0.96 ≤ peakIntegral 12 0.62 1.5 := by norm_num [peakIntegral]
    rw [← area_add hf _ 0 (1.5/√(totalY m a b u))]
    refine le_add_of_le_of_nonneg (hl.trans hi) (area_nn (div_le_div_of_nonneg_right hc₀ hc.root.le) ?_)
    intro t ht
    exact (mul_nonneg hv (Real.exp_pos _).le).trans (hc.point h.wide
      ((by positivity : 0 ≤ 1.5/√(totalY m a b u)).trans ht.1)
      (ht.2.trans ((div_le_one hc.root).mpr hw)) ht.2)
  rcases le_total u 1.2 with he|he
  · have hw : 2.07/√(totalY m a b u) ≤ 0.6 := by
      rw [div_le_iff₀ hc.root]
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,Real.sq_sqrt hc.pos.le]
      linarith [h.weight_min]
    have hi := area0 (c:=2.07) (by norm_num) ((div_le_one hc.root).mp (by linarith))
      (wt_bound (by norm_num) h.weight_min (by norm_num) (by norm_num [weight]))
    refine hc.after h.wide hf (A:=1.17) (β:=0.54)
      (fun _ => h.short he (by norm_num) (h.relative_low he) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hw hi ?_
    have hs : Real.exp (-(0.54*2.07^2)/2) ≤ 0.315 := by apply exp_hi 2 <;> norm_num [taylor]
    linarith
  have hw : 2.32/√(totalY m a b u) ≤ 0.6 := by
    rw [div_le_iff₀ hc.root]
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt hc.pos.le]
    linarith [h.weight_high he]
  have hi := area0 (c:=2.32) (by norm_num) ((div_le_one hc.root).mp (by linarith))
    (wt_bound (by norm_num) (h.weight_high he) (by norm_num) (by norm_num [weight]))
  refine hc.after h.wide hf (A:=1.17) (β:=0.42)
    (fun _ => h.short h.high (by norm_num) h.relative (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hw hi ?_
  have hs : Real.exp (-(0.42*2.32^2)/2) ≤ 0.324 := by apply exp_hi 2 <;> norm_num [taylor]
  linarith

end Narayana.Wing
