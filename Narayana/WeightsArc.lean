module

public import Narayana.OscSum

@[expose] public section

noncomputable section
namespace Narayana.Arc
open Finset Real MeasureTheory
open scoped Topology

/-! Finite telescoping comparisons for log(2m/j). -/

def weight (m j : ℕ) := Real.log (2*(m:ℝ)/(j+1))
def primitiveW (m j : ℕ) := ((j:ℝ)+1)*(1+weight m j)

theorem w_decr {m : ℕ} (hm : 0 < (m:ℝ)) (j : ℕ) : weight m (j+1) ≤ weight m j := by
  unfold weight
  apply Real.log_le_log (by positivity)
  push_cast
  gcongr
  linarith

theorem w_last {m : ℕ} (hm : 1 ≤ (m:ℝ)) : 0 ≤ weight m m := by
  apply Real.log_nonneg
  rw [one_le_div (by positivity)]
  linarith

theorem primitiveW_step {m : ℕ} (hm : 0 < (m:ℝ)) (j : ℕ) :
    primitiveW m (j+1) - primitiveW m j ≤ weight m j := by
  let x := (j:ℝ)+1
  have hp : 0 < x := by unfold x; positivity
  have hh : ((j+1 : ℕ):ℝ)+1 = x+1 := by simp [x]
  have he : weight m (j+1) - weight m j = Real.log (x/(x+1)) := by
    rw [weight,weight,hh,← Real.log_div (by positivity) (by positivity)]
    congr 1
    unfold x
    field_simp
  have h₁ := Real.log_le_sub_one_of_pos (by positivity : 0 < x/(x+1))
  rw [← he] at h₁
  have h₂ := mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ x+1)
  rw [mul_sub (x+1) (_ / _),mul_div_cancel₀ _ (by positivity)] at h₂
  rw [primitiveW,primitiveW,hh]
  unfold x at *
  linarith

theorem primitiveW_last {m : ℕ} (hm : 1 ≤ (m:ℝ)) :
    (m:ℝ)*(1+Real.log 2) ≤ primitiveW m m := by
  have hp : 0 < (m:ℝ) := by linarith
  have he : Real.log 2 - weight m m = Real.log (((m:ℝ)+1)/m) := by
    rw [weight,← Real.log_div (by norm_num) (by positivity)]
    congr 1
    field_simp
  have h₁ := Real.log_le_sub_one_of_pos (by positivity : 0 < ((m:ℝ)+1)/m)
  rw [← he] at h₁
  have h₂ := mul_le_mul_of_nonneg_left h₁ hp.le
  rw [mul_sub (m:ℝ) (_ / _),mul_div_cancel₀ _ hp.ne'] at h₂
  rw [primitiveW]
  linarith [w_last hm]

variable {m k : ℕ} {t r θ : ℝ} (h : Sector m t r θ k)
include h

theorem Sector.w_first : weight m k ≤ Real.log (2*r) := by
  have hm := h.mp
  have hr := h.rp
  refine Real.log_le_log (by positivity) ?_
  rw [div_le_iff₀ (by positivity)]
  linarith [(div_le_iff₀ hr).mp h.high]

theorem Sector.sum_weights :
    (m:ℝ)*(1+Real.log 2)-((m:ℝ)/r+((k:ℝ)+1)*Real.log (2*r)) ≤
      ∑ j ∈ Ico k m, weight m j := by
  have h₁ : primitiveW m k ≤ ((m:ℝ)/r+((k:ℝ)+1)*Real.log (2*r)) := by
    have hm := h.mp
    have hr := h.rp
    have hp : 0 < (k:ℝ)+1 := by positivity
    have ha : weight m k - Real.log (2*r) = Real.log (((m:ℝ)/r)/(k+1)) := by
      rw [weight,← Real.log_div (by positivity) (by positivity)]
      congr 1
      field_simp
    have hb := Real.log_le_sub_one_of_pos (by positivity : 0 < ((m:ℝ)/r)/(k+1))
    rw [← ha] at hb
    have hc := mul_le_mul_of_nonneg_left hb hp.le
    rw [mul_sub ((k:ℝ)+1) (_/_),mul_div_cancel₀ _ hp.ne'] at hc
    unfold primitiveW
    linarith
  have h₂ := sum_le_sum (s:=Ico k m) fun j _ => primitiveW_step h.mp j
  rw [sum_Ico_sub _ h.inRange] at h₂
  exact le_trans (sub_le_sub (primitiveW_last (by linarith [h.big])) h₁) h₂

theorem Sector.sum_cos_weights :
    (∑ j ∈ Ico k m, weight m j * cosine θ j) ≤
      Real.log (2*r)*((m:ℝ)/(2*r)+1/2) := by
  have hr := h.rp
  exact (weighted_sum h.inRange (weight m) (cosine θ) (w_decr h.mp)
    (w_last (by linarith [h.big])) h.cos_sum).trans
      (mul_le_mul_of_nonneg_right h.w_first (by positivity))

end Narayana.Arc
