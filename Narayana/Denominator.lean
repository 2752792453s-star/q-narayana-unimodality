module

public import Narayana.WeightsArc
public import Narayana.Barrier

@[expose] public section

noncomputable section
namespace Narayana.Arc
open Finset Real MeasureTheory
open scoped Topology

/-! Long arc denominator. The oscillatory bound is used only for
the indices after k, and only when r ≥ 5/3. -/

theorem log_chord {z a : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) (ha : 0 ≤ a) :
    z*Real.log (1+a) ≤ Real.log (1+z*a) := by
  rw [Real.le_log_iff_exp_le (by positivity)]
  have h := chord_exp hz hz' 0 (Real.log (1+a))
  rw [zero_add,zero_add,Real.exp_zero,Real.exp_log (by positivity)] at h
  rw [mul_comm]
  linarith

theorem osc_chord {x : ℝ} (hx : 0 < x) (t : ℝ) :
    Real.log (2/x)*sin (t*x/2)^2 ≤ osc 1 t x := by
  have hs := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_one (t*x/2)) 2
  rw [sq_abs,one_pow] at hs
  have h := log_chord (sq_nonneg _) hs (show 0 ≤ 1/sinh (x/2)^2 by positivity)
  rw [wall_sq hx,← mul_div_assoc,mul_one] at h
  rw [osc,ratio,one_mul,div_pow,sq_abs,le_div_iff₀ (by norm_num)]
  linarith [mul_le_mul_of_nonneg_right (wall_lower hx) (sq_nonneg (sin (t*x/2)))]

variable {m k : ℕ} {t r θ : ℝ} (h : Sector m t r θ k)
include h

theorem Sector.chord {j : ℕ} (hj : j < m) :
    (weight m j-weight m j*cosine θ j)/2 ≤ osc 1 t (stepX m j) := by
  have hx := (stepX_range hj).1
  refine le_trans ?_ (osc_chord hx t)
  have he : Real.log (2/stepX m j) = weight m j := by
    rw [stepX,div_div_eq_mul_div,weight,Nat.cast_add,Nat.cast_one]
  rw [he,h.grid,Real.sin_sq,cosine,
    show Real.cos (((j:ℝ)+1)*θ) = 2*Real.cos (((j:ℝ)+1)*θ/2)^2-1 by
      rw [← Real.cos_two_mul,show 2*(((j:ℝ)+1)*θ/2)=((j:ℝ)+1)*θ by ring]]
  exact le_of_eq (by ring)

theorem Sector.after_cut :
    ((m:ℝ)*(1+Real.log 2)-((m:ℝ)/r+((k:ℝ)+1)*Real.log (2*r))-
      Real.log (2*r)*((m:ℝ)/(2*r)+1/2))/2 ≤
      ∑ j ∈ Ico k m, osc 1 t (stepX m j) := by
  have hh := sum_le_sum (s:=Ico k m) fun j hj => h.chord (mem_Ico.mp hj).2
  rw [← Finset.sum_div,sum_sub_distrib] at hh
  exact (div_le_div_of_nonneg_right (sub_le_sub h.sum_weights h.sum_cos_weights) (by norm_num)).trans hh

theorem Sector.large (hr : 5/3 ≤ r) : 0.78*m ≤ ∑ j ∈ range m, osc 1 t (stepX m j) := by
  rw [← Finset.sum_range_add_sum_Ico _ h.inRange]
  exact (numeric_high h.big hr h.hi h.low h.high).trans (add_le_add h.head_sum h.after_cut)

omit h in
theorem denominator {m : ℕ} (hm : 108 ≤ m) {t : ℝ} (ht : π ≤ t) (ht' : t ≤ π*m) :
    0.78*m ≤ ∑ j ∈ range m, osc 1 t (stepX m j) := by
  obtain ⟨r,θ,k,h⟩ := sector_exists hm ht ht'
  rcases le_total r (5/3) with h'|h'
  · exact h.small h'
  · exact h.large h'

end Narayana.Arc
