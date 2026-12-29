module

public import Narayana.Head

@[expose] public section

noncomputable section
namespace Narayana.Arc
open Finset Real MeasureTheory
open scoped Topology

/-! Weighted trigonometric cancellation. We use a one-sided
summation-by-parts inequality because only an upper bound is needed. -/

theorem weighted_sum {k m : ℕ} (hk : k ≤ m) (w c : ℕ → ℝ) {A : ℝ}
    (hw : ∀ j, w (j+1) ≤ w j) (hn : 0 ≤ w m)
    (hc : ∀ j, k ≤ j → (∑ i ∈ Ico k j, c i) ≤ A) :
    (∑ i ∈ Ico k m, w i * c i) ≤ w k*A := by
  have h (n : ℕ) (hkn : k ≤ n) :
      (∑ i ∈ Ico k n, w i * c i) ≤ w k*A + w n*((∑ i ∈ Ico k n, c i)-A) := by
    induction n, hkn using Nat.le_induction with
    | base => simp
    | succ n hkn ih =>
      have he := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hw n))
        (sub_nonpos.mpr (hc (n+1) (by omega)))
      rw [sum_Ico_succ_top hkn] at he
      rw [sum_Ico_succ_top hkn,sum_Ico_succ_top hkn]
      linarith
  exact (h m hk).trans (add_le_of_nonpos_right
    (mul_nonpos_of_nonneg_of_nonpos hn (sub_nonpos.mpr (hc m hk))))

def cosine (θ : ℝ) (i : ℕ) := Real.cos (((i:ℝ)+1)*θ)
def phase (θ : ℝ) (n : ℕ) := Real.sin (((n:ℝ)+1/2)*θ)

theorem cos_step (θ : ℝ) (j : ℕ) :
    2*sin (θ/2)*cosine θ j = phase θ (j+1) - phase θ j := by
  unfold cosine phase
  push_cast
  rw [show ((j:ℝ)+1+1/2)*θ=(j+1)*θ+θ/2 by ring,
    show ((j:ℝ)+1/2)*θ=(j+1)*θ-θ/2 by ring,Real.sin_add,Real.sin_sub]
  ring

variable {m k : ℕ} {t r θ : ℝ} (h : Sector m t r θ k)
include h

theorem Sector.first_phase : -sin (θ/2) ≤ phase θ k := by
  have h₁ := h.cut.1
  have h₂ := h.cut.2
  have hp := h.theta_le
  rw [phase,neg_le_iff_add_nonneg]
  have hl : sin (((k:ℝ)+1/2)*θ - π) ≤ sin (θ/2) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  rw [Real.sin_sub_pi] at hl
  linarith

theorem Sector.sine_lower : r/m ≤ sin (θ/2) := by
  have hm := h.mp
  have hp := Real.pi_pos
  have hz := Real.mul_le_sin (by linarith [h.thetap] : 0 ≤ θ/2) (by linarith [h.theta_le])
  exact le_trans (by rw [h.angle,h.freq]; apply le_of_eq; field_simp) hz

theorem Sector.cos_sum (n : ℕ) (hk : k ≤ n) :
    (∑ j ∈ Ico k n, cosine θ j) ≤ (m:ℝ)/(2*r)+1/2 := by
  have hr := h.rp
  have hm := h.mp
  have hp := h.sine_lower
  have hs := lt_of_lt_of_le (by positivity) hp
  have he : 2*sin (θ/2)*(∑ j ∈ Ico k n, cosine θ j) = phase θ n - phase θ k := by
    rw [Finset.mul_sum,← sum_Ico_sub _ hk]
    exact Finset.sum_congr rfl fun j _ => cos_step θ j
  have h₁ : phase θ n ≤ 1 := Real.sin_le_one _
  have h₂ := mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ (m:ℝ)/r)
  rw [div_mul_div_cancel₀ hr.ne',div_self hm.ne'] at h₂
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*sin (θ/2))
  rw [he,show 2*sin (θ/2)*((m:ℝ)/(2*r)+1/2) = (m:ℝ)/r*sin (θ/2)+sin (θ/2) by ring]
  linarith [h.first_phase]

end Narayana.Arc
