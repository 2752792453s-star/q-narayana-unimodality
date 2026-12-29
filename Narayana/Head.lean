module

public import Narayana.HeadFunction

@[expose] public section

noncomputable section
namespace Narayana.Arc
open Finset Real MeasureTheory
open scoped Topology

/-! Split the denominator at k = floor(m/r). Indices j are zero-based. -/

structure Sector (m : ℕ) (t r θ : ℝ) (k : ℕ) : Prop where
  big : 108 ≤ (m:ℝ)
  lo : 1 ≤ r
  hi : r ≤ m
  freq : t = π*r
  angle : θ = t/m
  low : (k:ℝ) ≤ m/r
  high : (m:ℝ)/r ≤ (k:ℝ)+1
  inRange : k ≤ m

theorem sector_exists {m : ℕ} {t : ℝ} (hm : 108 ≤ m) (ht : π ≤ t) (ht' : t ≤ π*m) :
    ∃ r θ k, Sector m t r θ k := by
  let r := t/π
  have hlo : 1 ≤ r := (one_le_div Real.pi_pos).mpr ht
  have hhi : r ≤ m := (div_le_iff₀ Real.pi_pos).mpr (by linarith)
  have hp : 0 < r := by linarith
  refine ⟨r,t/m,⌊(m:ℝ)/r⌋₊,by exact_mod_cast hm,hlo,hhi,?_,rfl,?_,?_,?_⟩
  · exact (mul_div_cancel₀ _ Real.pi_pos.ne').symm
  · exact Nat.floor_le (by positivity)
  · exact (Nat.lt_floor_add_one _).le
  · exact Nat.floor_le_of_le (div_le_self (by positivity) hlo)

variable {m k : ℕ} {t r θ : ℝ} (h : Sector m t r θ k)
include h

theorem Sector.mp : 0 < (m:ℝ) := by linarith [h.big]
theorem Sector.rp : 0 < r := by linarith [h.lo]
theorem Sector.tp : 0 < t := h.freq.symm ▸ mul_pos Real.pi_pos h.rp

theorem Sector.thetap : 0 < θ := h.angle.symm ▸ div_pos h.tp h.mp

theorem Sector.theta_le : θ ≤ π := by
  rw [h.angle,div_le_iff₀ h.mp,h.freq]
  exact mul_le_mul_of_nonneg_left h.hi Real.pi_pos.le

theorem Sector.grid (j : ℕ) : t*stepX m j/2 = ((j:ℝ)+1)*θ/2 := by
  rw [h.angle,stepX]
  push_cast
  ring

theorem Sector.cut : k*θ ≤ π ∧ π ≤ ((k:ℝ)+1)*θ := by
  have hp := Real.pi_pos
  have hm := h.mp
  have hr := h.rp
  rw [h.angle,h.freq]
  have h₁ := mul_le_mul_of_nonneg_left ((le_div_iff₀ hr).mp h.low) hp.le
  have h₂ := mul_le_mul_of_nonneg_left ((div_le_iff₀ hr).mp h.high) hp.le
  field_simp
  constructor <;> linarith [h.low,h.high,(le_div_iff₀ hr).mp h.low,(div_le_iff₀ hr).mp h.high]

theorem Sector.head_ratio {j : ℕ} (hj : j < k) :
    1.9*r ≤ ratio 1 t (stepX m j) := by
  obtain ⟨hx,hx'⟩ := stepX_range (hj.trans_le h.inRange)
  have ht := h.tp
  have hu : t*stepX m j/2 ≤ π/2 := by
    rw [h.grid]
    have he : (j:ℝ)+1 ≤ k := by exact_mod_cast hj
    linarith [mul_le_mul_of_nonneg_right he h.thetap.le,h.cut.1]
  have hn : r*stepX m j ≤ |sin (t*stepX m j/2)| := by
    refine le_trans ?_ (le_abs_self _)
    refine le_trans ?_ (Real.mul_le_sin (by positivity) hu)
    rw [h.freq]
    have := Real.pi_pos
    field_simp
    exact le_rfl
  have hh := Real.sinh_pos_iff.mpr (show 0 < 1*stepX m j/2 by positivity)
  rw [ratio,le_div_iff₀ hh]
  have hs : 1.9*sinh (1*stepX m j/2) ≤ stepX m j := by
    have he := sinh_compare (s:=1) one_pos hx hx'
    have h₁ : 1.9*sinh (1*1/2) ≤ 1 := sinh12.trans (Real.sin_le_one _)
    linarith [mul_le_mul_of_nonneg_left h₁ hx.le]
  exact le_trans (by linarith [mul_le_mul_of_nonneg_left hs h.rp.le]) hn

omit h in
theorem head_gain : 2.54*sinh (1*(2/3)/2) ≤ sin (π*(2/3)/2) := by
  have h₁ : Real.exp (1/3) ≤ 1.396 := by apply exp_hi 1 <;> norm_num [taylor]
  have h₂ : 0.716 ≤ Real.exp (-(1/3)) := by apply exp_lo 1 <;> norm_num [taylor]
  have h₃ : 1.73 ≤ √(3:ℝ) := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  rw [show (1:ℝ)*(2/3)/2=1/3 by norm_num,Real.sinh_eq,
    show π*(2/3)/2=π/3 by ring,Real.sin_pi_div_three]
  linarith

theorem Sector.high_ratio {j : ℕ} (hj : j < 2*k/3) :
    2.54*r ≤ ratio 1 t (stepX m j) := by
  have hm := h.mp
  have hr := h.rp
  have hx := (stepX_range (show j < m by have := h.inRange; omega)).1
  have hsmall : r*stepX m j ≤ 2/3 := by
    have hl : 3*((j+1:ℕ):ℝ) ≤ 2*k := by exact_mod_cast (show 3*(j+1) ≤ 2*k by omega)
    rw [stepX,← mul_div_assoc,div_le_div_iff₀ hm (by norm_num)]
    linarith [mul_le_mul_of_nonneg_right hl hr.le,(le_div_iff₀ hr).mp h.low]
  have ha := ratio_lower one_pos le_rfl Real.pi_pos le_rfl le_rfl (mul_pos hr hx)
    hsmall (by norm_num) (by norm_num) head_gain
  rw [ratio,le_div_iff₀ (Real.sinh_pos_iff.mpr (by positivity))] at ha
  have hb := sinh_compare one_pos hx
    (le_mul_of_one_le_left hx.le h.lo)
  have hc : r*sinh (1*stepX m j/2) ≤ sinh (1*(r*stepX m j)/2) := by
    apply le_of_mul_le_mul_left _ hx
    linarith
  rw [ratio,le_div_iff₀ (Real.sinh_pos_iff.mpr (by positivity)),h.freq,mul_assoc π]
  linarith

theorem Sector.high_one {j : ℕ} (hj : j < 2*k/3) :
    headL r+0.24 ≤ osc 1 t (stepX m j) := by
  have hr := h.rp
  have he : Real.exp 0.48 ≤ 1.6161 := by apply exp_hi 1 <;> norm_num [taylor]
  rw [headL,osc,le_div_iff₀ (by norm_num),Real.le_log_iff_exp_le (by positivity),
    show (Real.log (1+1.9^2*r^2)/2+0.24)*2 = Real.log (1+1.9^2*r^2)+0.48 by ring,
    Real.exp_add,Real.exp_log (by positivity)]
  have hh := mul_le_mul_of_nonneg_left he (show 0 ≤ 1+1.9^2*r^2 by positivity)
  linarith only [hh,pow_le_pow_left₀ (by positivity) (h.high_ratio hj) 2,
    pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) h.lo 2]

theorem Sector.head_one {j : ℕ} (hj : j < k) :
    headL r ≤ osc 1 t (stepX m j) := by
  have hr := h.rp
  rw [headL,osc]
  apply div_le_div_of_nonneg_right _ (by norm_num : (0:ℝ) ≤ 2)
  apply Real.log_le_log (by positivity)
  rw [← mul_pow]
  exact add_le_add_right (pow_le_pow_left₀ (by positivity) (h.head_ratio hj) 2) _

theorem Sector.head_sum :
    (k:ℝ)*headL r + 0.16*((m:ℝ)/r) - 0.32 ≤ ∑ j ∈ range k, osc 1 t (stepX m j) := by
  have hh : (∑ j ∈ range k, (headL r + (if j < 2*k/3 then 0.24 else 0))) ≤
      ∑ j ∈ range k, osc 1 t (stepX m j) := by
    refine sum_le_sum fun j hj => ?_
    split
    · exact h.high_one (by assumption)
    · rw [add_zero]; exact h.head_one (mem_range.mp hj)
  have hf : (range k).filter (fun j => j < 2*k/3) = range (2*k/3) := by
    ext j; simp only [mem_filter,mem_range]; omega
  rw [sum_add_distrib,← sum_filter,hf,sum_const,sum_const,card_range,card_range,
    nsmul_eq_mul,nsmul_eq_mul] at hh
  have hk : 2*(k:ℝ) ≤ 3*((2*k/3:ℕ):ℝ)+2 := by
    exact_mod_cast (show 2*k ≤ 3*(2*k/3)+2 by omega)
  linarith [h.high]

theorem Sector.small (hr : r ≤ 5/3) :
    0.78*m ≤ ∑ j ∈ range m, osc 1 t (stepX m j) := by
  have h₁ := sum_le_sum_of_subset_of_nonneg (range_mono h.inRange)
    (fun j _ _ => osc_nonneg 1 t (stepX m j))
  refine le_trans ?_ (h.head_sum.trans h₁)
  have h₂ := mul_le_mul_of_nonneg_left (head_small h.lo hr) (Nat.cast_nonneg (α:=ℝ) k)
  have h₃ := (div_le_iff₀ h.rp).mp h.high
  have h₄ : 0.6*m ≤ (m:ℝ)/r := (le_div_iff₀ h.rp).mpr
    (by linarith [mul_le_mul_of_nonneg_left hr h.mp.le])
  linarith [h.big]

end Narayana.Arc
