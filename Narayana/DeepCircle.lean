module

public import Narayana.LatticeRect
public import Narayana.WideControl

@[expose] public section

noncomputable section
namespace Narayana.Wing
open Finset Real MeasureTheory Arc
open scoped Topology

/-! Integral over the whole circle when u ≥ 6.5. -/
theorem setting_three : Setting 252 3.83 0.149 0.38 1.07 0.52 := by
  have hh : Real.exp (-(0.149*3.83^2)/2) ≤ 0.3353 := by apply exp_hi 2 <;> norm_num [taylor]
  constructor <;> norm_num [weight]
  linarith

variable {m a b : ℕ} {u M t z d : ℝ} (r : Scale m a b u M) (hu : 6.5 ≤ u)
include r hu

theorem Scale.deep_core (hf : Continuous (pathValue m a b u M)) :
    0.52 ≤ area (pathValue m a b u M) (12*M) 0 0.38 := by
  refine setting_three.gain (r.wide_control hu) (by linarith [r.wide]) r.wide hf ?_
  intro t ht ht'
  have h₁ := r.denom_four hu ht le_rfl (by linarith)
  have h₂ := r.wide_numer hu t
  have h₃ := r.raw t
  have ht₂ := pow_le_pow_left₀ ht ht' 2
  have hMp := r.Mp
  have hp : 0 ≤ M*t^2 := by positivity
  have hv : 1.89*M*t^2 ≤ M*t^2*(2.32-1.05*t^2)/(1+t^2) := by
    rw [le_div_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left ht₂ hp]
  linarith

theorem Scale.deep_bound (hz : 0 ≤ z) (ht : z ≤ t) (ht' : t ≤ 0.7)
    (he : d ≤ z^2*(2.32-1.05*z^2)/(2*(1+z^2))-0.0031) :
    d*M ≤ fall m a b u t := by
  have h₁ := r.denom_four hu hz ht ht'
  have h₂ := r.large_numer (by linarith) t
  have hx : Real.exp (-6.5) ≤ 0.00151 := by apply exp_hi 7 <;> norm_num [taylor]
  have h₃ := (Real.exp_le_exp.mpr (neg_le_neg hu)).trans hx
  have hn : (∑ j ∈ range m, ell t (numer m a b u j)) ≤ 0.0031*M :=
    h₂.trans (mul_le_mul_of_nonneg_right (by linarith) r.Mp.le)
  have hh : (d+0.0031)*M ≤ (M*z^2*(2.32-1.05*z^2)/(1+z^2))/2 := by
    rw [show M*z^2*(2.32-1.05*z^2)/(1+z^2)/2 =
      z^2*(2.32-1.05*z^2)/(2*(1+z^2))*M by field_simp]
    exact mul_le_mul_of_nonneg_right (by linarith) r.Mp.le
  linarith [r.raw t]

set_option maxHeartbeats 2000000 in
theorem Scale.deep_transition (hf : Continuous (pathValue m a b u M)) :
    -0.15 ≤ area (pathValue m a b u M) (12*M) 0.38 0.7 := by
  have hh := r.wide
  have B : Bands m a b u M (12*M) M 21 0.756 0.38 0.7 :=
    ⟨hf,hh,by norm_num,r.Mp,root_bound (by norm_num) hh (by norm_num) le_rfl (by norm_num),
      by norm_num,by norm_num,by norm_num⟩
  have e1 := B.piece (i:=0.38) (j:=0.45) (C:=1.097) (d:=0.1337) (s:=0.060404) (e:=0.0737)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by apply exp_hi 3 <;> norm_num [taylor]) (by norm_num)
    (fun _ _ hq ht _ => r.deep_bound hu (by norm_num) ht hq (by norm_num))
  have e2 := B.piece (i:=0.45) (j:=0.55) (C:=1.142) (d:=0.17434) (s:=0.0257289) (e:=0.0467)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by apply exp_hi 4 <;> norm_num [taylor]) (by norm_num)
    (fun _ _ hq ht _ => r.deep_bound hu (by norm_num) ht hq (by norm_num))
  have e3 := B.piece (i:=0.55) (j:=0.7) (C:=1.221) (d:=0.22942) (s:=0.0080925) (e:=0.0236)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by apply exp_hi 5 <;> norm_num [taylor]) (by norm_num)
    (fun _ _ hq ht _ => r.deep_bound hu (by norm_num) ht hq (by norm_num))
  have result := e1
  replace result := add_le_add result e2
  rw [area_add hf] at result
  replace result := add_le_add result e3
  rw [area_add hf] at result
  rw [clip_left B.order,clip_right B.order le_rfl] at result
  linarith only [result]

theorem Scale.deep_finish (hf : Continuous (pathValue m a b u M)) :
    0 < ∫ t in (0:ℝ)..π*M, (pathValue m a b u M t).re := by
  have hh := r.remote (by linarith : 2 ≤ u) (by linarith [r.Mp] : 12*M ≤ 13*M) hf
  apply area_pos (W:=12*M)
  rw [← area_add hf _ 0 π,← area_add hf _ 0 0.7,← area_add hf _ 0 0.38]
  linarith [r.deep_core hu hf,r.deep_transition hu hf,r.wide_bridge hu hf]

end Narayana.Wing
