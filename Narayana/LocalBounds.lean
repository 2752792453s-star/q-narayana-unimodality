module

public import Narayana.LogComponents

@[expose] public section

noncomputable section
namespace Narayana.Arc
open Finset Real MeasureTheory
open scoped Topology

/-! The functions X and Y are computed from the same M that selected u. -/

def realX (M : Average) (u t : ℝ) := M (xr u t)
def imagY (M : Average) (u t : ℝ) := M (yi u t)

variable {M : Average} {v s u t d N : ℝ} {H : ℂ → ℂ} (m : Mix M v) (h : Central u t)
include m h

theorem drift (he : tilt M u = d) :
    localLog M (pt u t) - localLog M u + (-(d:ℂ))*(pt u t-u) =
      pt (realX M u t) (imagY M u t) := by
  have ex : realX M u t = M (ψr (pt u t)) - M (axisLog u) :=
    m.sub h.good.cr (cAxis u)
  have ey : imagY M u t = M (ψi (pt u t)) - t*d := by
    rw [imagY,show yi u t = (fun z => ψi (pt u t) z - t*slope u z) by rfl,
      m.sub h.good.ci (continuousOn_const.fun_mul (cSlope u)),m.scale t (slope u),← he,tilt]
  rw [ex,ey,log_axis m,localLog]
  unfold pt
  push_cast
  ring

theorem kernel_pt (hm : Models H M) (he : tilt M u = d) :
    kernel N u d H (pt u t) =
      pref N (pt u t) * Complex.exp (pt (realX M u t) (imagY M u t)) := by
  rw [kernel,hm _ (by rw [pt_re]; exact h.u0) h.good _ h.u0,mul_assoc,← Complex.exp_add,drift m h he]

theorem realX_low : -(v*t^2)/(2*(1-0.23*t^2)) ≤ realX M u t := by
  have hd := (h.b (show 0 ∈ window by constructor <;> norm_num)).1
  exact le_trans (by apply le_of_eq; field_simp) (m.lower h.cx (fun _ hz => h.x_low hz))

theorem realX_high :
    realX M u t ≤ -(v*t^2)/2*(1-(6*u^2)/12) := by
  have hu := h.u0
  have ht := h.t0
  exact (m.above h.cx (by positivity) (fun _ hz => h.x_high hz)).trans_eq (by ring)

theorem imagY_low : 0 ≤ imagY M u t := by
  simpa [imagY] using m.lower h.cy (fun _ hz => h.y_low hz)

theorem imagY_high :
    imagY M u t ≤ u*v*t^3/(6*(1-0.23*t^2)^2) := by
  have hu := h.u0
  have ht := h.t0
  have hd := (h.b (show 0 ∈ window by constructor <;> norm_num)).1
  exact (m.above h.cy (by positivity) (fun _ hz => h.y_high hz)).trans_eq (by field_simp; ring)

theorem realX_le {c : ℝ} (hv : 0 ≤ v) (hc : c ≤ (1-(6*u^2)/12)/2) :
    realX M u t ≤ -c*v*t^2 := by
  linarith [realX_high m h,mul_le_mul_of_nonneg_right hc (mul_nonneg hv (sq_nonneg t))]

theorem imagY_le {c : ℝ} (hv : 0 ≤ v) (hc : 1 ≤ c*(6*(1-0.23*t^2)^2)) :
    imagY M u t ≤ c*u*v*t^3 := by
  have hd := (h.b (show 0 ∈ window by constructor <;> norm_num)).1
  have h₁ := h.t0
  have h₂ := h.u0
  refine le_trans (imagY_high m h) ?_
  rw [div_le_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left hc (show 0 ≤ u*v*t^3 by positivity)]

theorem XY_inner (hv : 0 ≤ v) (ht : t ≤ 1) :
    realX M u t ≤ -0.315*v*t^2 ∧ imagY M u t ≤ 0.29*u*v*t^3 := by
  have h₁ := pow_le_pow_left₀ h.u0.le h.u1 2
  have h₂ := pow_le_pow_left₀ h.t0 ht 2
  exact ⟨realX_le m h hv (by linarith),imagY_le m h hv (by
    have h₃ : 0.77 ≤ 1-0.23*t^2 := by linarith
    linarith [pow_le_pow_left₀ (by norm_num) h₃ 2])⟩

theorem XY_edge (hv : 0 ≤ v) (ht : t ≤ 1.3) :
    realX M u t ≤ -0.315*v*t^2 ∧ imagY M u t ≤ 0.45*u*v*t^3 := by
  have h₁ := pow_le_pow_left₀ h.u0.le h.u1 2
  have h₂ := pow_le_pow_left₀ h.t0 ht 2
  exact ⟨realX_le m h hv (by linarith),imagY_le m h hv (by
    have h₃ : 0.611 ≤ 1-0.23*t^2 := by linarith
    linarith [pow_le_pow_left₀ (by norm_num) h₃ 2])⟩

theorem X_close (hv : 18 ≤ v) (ht : v*t^2 ≤ 1) : -0.51 ≤ realX M u t := by
  have hd := (h.b (show 0 ∈ window by constructor <;> norm_num)).1
  refine le_trans ?_ (realX_low m h)
  rw [le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hv (sq_nonneg t)]

end Narayana.Arc
