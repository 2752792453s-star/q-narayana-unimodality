module

public import Narayana.SmallEnd

@[expose] public section

noncomputable section
namespace Narayana.Wing
open Finset Real MeasureTheory Arc
open scoped Topology

/-! The arc past the first sine maximum, for 0.86 ≤ u ≤ 2. -/
variable {m a b : ℕ} {u M t : ℝ}

theorem Scale.order (r : Scale m a b u M) : π/u ≤ π*M := by
  rw [div_le_iff₀ r.up]
  have h := r.toBase.mbig
  rw [r.eq] at h
  linarith [mul_le_mul_of_nonneg_left h Real.pi_pos.le,Real.pi_pos]

theorem Close.last (h : Close m a b u M) (hf : Continuous (pathValue m a b u M)) :
    -0.09 ≤ area (pathValue m a b u M) (totalY m a b u) (π/u) (π*M) := by
  have hu := h.toScale.up
  have hM := h.toScale.Mp
  have hn := h.toScale.toBase.mbig
  have B : Bands m a b u M (totalY m a b u) m 108 0.137 (π/u) (π*M) :=
    ⟨hf,hn,by norm_num,hM,root_bound (by norm_num) hn (by norm_num)
      h.toScale.totalY_le (by norm_num),by norm_num,by positivity,h.toScale.order⟩
  have h₂ := mul_le_mul_of_nonneg_right Real.pi_lt_d4.le hM.le
  rcases le_total u 1.65 with he|he
  · refine B.outer (C:=3.67) (d:=0.161) (s:=0.000000029)
      (by norm_num) ?_ (by norm_num) (by apply exp_hi 18 <;> norm_num [taylor])
      (by norm_num) (fun _ => h.long_low he)
    linarith [mul_le_mul_of_nonneg_right h.low hM.le,h.eq]
  · refine B.outer (C:=1.92) (d:=0.148) (s:=0.000000115)
      (by norm_num) ?_ (by norm_num) (by apply exp_hi 16 <;> norm_num [taylor])
      (by norm_num) (fun _ => h.long_high he)
    linarith [mul_le_mul_of_nonneg_right he hM.le,h.eq]

end Narayana.Wing
