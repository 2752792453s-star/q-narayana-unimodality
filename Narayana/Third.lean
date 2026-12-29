module

public import Narayana.JoinConstants

@[expose] public section

noncomputable section
namespace Narayana.Arc
open Finset Real MeasureTheory
open scoped Topology

/-! The horizontal connector at t = π. -/

theorem ratio_pi {s x y c : ℝ} (hs : 0 < s) (hx : 0 < x) (hx' : x ≤ 1)
    (hy : 1+x ≤ y) (h₀ : 1/2 ≤ c) (hc : 2 ≤ π*(1+x)*c) :
    ratio s π y ≤ c * ratio s π x := by
  have hp := Real.pi_pos
  have hc0 : 0 < c := by linarith
  have hxy : x ≤ y := by linarith
  by_cases hh : 2 ≤ y
  · exact (ratio_half hs hp le_rfl hx hx' hxy (by nlinarith)).trans
      (mul_le_mul_of_nonneg_right h₀ (ratio_nonneg hs hx _))
  apply ratio_upper hs hx hxy hc0.le
  have h₁ : 0 ≤ π*x/2 := by positivity
  have h₂ : π*x/2 ≤ π/2 := by nlinarith
  have h₃ : 0 ≤ π*y/2 := by have := hx.trans_le hxy; positivity
  have h₄ : π*y/2 ≤ π := by nlinarith
  have h₅ : π-π*y/2 ≤ π/2-π*x/2 := by nlinarith
  have h₆ : sin (π*y/2) ≤ cos (π*x/2) := by
    rw [← Real.sin_pi_div_two_sub,← Real.sin_pi_sub (π*y/2)]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) h₅
  have h₇ : 2 ≤ π*y*c := hc.trans (by gcongr)
  have h₈ := Real.sin_nonneg_of_nonneg_of_le_pi h₁ (by linarith)
  rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h₃ h₄),abs_of_nonneg h₈]
  apply le_of_mul_le_mul_left _ hp
  linarith [mul_le_mul_of_nonneg_left h₆ (show 0 ≤ π*x by positivity),
    xcos_le_sin h₁ (by linarith),mul_le_mul_of_nonneg_right h₇ h₈]

theorem pi_left {s x y : ℝ} (hs : 0 < s) (hs' : s ≤ 1) (hx : 0 < x)
    (hx' : x ≤ 1/3) (hy : 1+x ≤ y) : 0.379 ≤ osc s π x - osc s π y := by
  have hp := Real.pi_pos
  have hl : (1:ℝ)/2 ≤ 2/π := by rw [le_div_iff₀ hp]; linarith [Real.pi_lt_four]
  have hc : 2 ≤ π*(1+x)*(2/π) := by field_simp; linarith
  have h := ratio_pi hs hx (by linarith) hy hl hc
  have hr := ratio_nonneg hs (by linarith : 0 < y) π
  refine gap_of (by norm_num : (0:ℝ) < 2.9) ?_ ?_ (by norm_num) log379
  · exact ratio_lower hs hs' hp le_rfl le_rfl hx hx' (by norm_num) (by norm_num) sinh16
  · rw [← mul_pow]
    exact pow_le_pow_left₀ hr h 2

theorem pi_right {s x y : ℝ} (hs : 0 < s) (hs' : s ≤ 1) (hx : 1/3 ≤ x)
    (hx' : x ≤ 1) (hy : 1+x ≤ y) : 0.442 ≤ osc s π x - osc s π y := by
  have hp := Real.pi_pos
  have hx0 : 0 < x := by linarith
  have h := ratio_pi hs hx0 hx' hy (le_refl (1/2)) (by nlinarith [Real.pi_gt_three])
  have hr := ratio_nonneg hs (by linarith : 0 < y) π
  refine gap_of (by norm_num : (0:ℝ) < 1.9) ?_ ?_ (by norm_num) log442
  · exact ratio_lower hs hs' hp le_rfl le_rfl hx0 hx' le_rfl (by norm_num) sinh12
  · rw [← mul_pow]
    exact pow_le_pow_left₀ hr h 2

theorem third_loss {m : ℕ} (hm : 0 < m) (a b : ℕ) {s : ℝ} (hs : 0 < s)
    (hs' : s ≤ 1) : 0.421*m ≤ loss m a b s π := by
  have hn : 0 < (m:ℝ) := by positivity
  have h : (∑ j ∈ range m, (0.442 - (if j < m/3 then 0.063 else 0))) ≤ loss m a b s π := by
    refine sum_le_sum fun j hj => ?_
    have h₁ := stepX_range (mem_range.mp hj)
    have h₂ := stepY_ge hm a b j
    split
    · rename_i hh
      have hx : stepX m j ≤ 1/3 := by
        rw [stepX,div_le_div_iff₀ hn (by norm_num),one_mul]
        exact_mod_cast (show (j+1)*3 ≤ m by omega)
      exact le_trans (by norm_num) (pi_left hs hs' h₁.1 hx h₂)
    · rename_i hh
      have hx : 1/3 ≤ stepX m j := by
        rw [stepX,div_le_div_iff₀ (by norm_num) hn,one_mul]
        exact_mod_cast (show m ≤ (j+1)*3 by omega)
      rw [sub_zero]
      exact pi_right hs hs' hx h₁.2 h₂
  have hf : (range m).filter (fun j => j < m/3) = range (m/3) := by
    ext j; simp only [mem_filter,mem_range]; omega
  rw [sum_sub_distrib,← sum_filter,hf,sum_const,sum_const,card_range,card_range,
    nsmul_eq_mul,nsmul_eq_mul] at h
  have hb : ((m/3:ℕ):ℝ) * 3 ≤ m := by exact_mod_cast Nat.div_mul_le_self m 3
  linarith

theorem pi_lift {s x y : ℝ} (hs : 0 < s) (hs' : s ≤ 1) (hx : 0 < x)
    (hx' : x ≤ 1/3) (hy : 1.6 ≤ y) : 0.68 ≤ osc s π x - osc s π y := by
  have hp := Real.pi_pos
  have h₀ : |sin (π*y/2)| ≤ 0.4*y := by
    rcases le_total y 2.5 with h|h
    · have hh := (Real.abs_sin_le_abs : |sin (π*y/2-π)| ≤ |π*y/2-π|)
      rw [Real.sin_sub_pi,abs_neg] at hh
      refine hh.trans (abs_le.mpr ?_)
      constructor <;> nlinarith [Real.pi_lt_d2,h,hy]
    · exact (Real.abs_sin_le_one _).trans (by linarith)
  have h₁ : x ≤ |sin (π*x/2)| := by
    have hh := Real.mul_le_sin (by positivity : 0 ≤ π*x/2)
      (by nlinarith : π*x/2 ≤ π/2)
    exact le_trans (by apply le_of_eq; field_simp) (hh.trans (le_abs_self _))
  have h₂ : ratio s π y ≤ 0.4*ratio s π x := by
    apply ratio_upper hs hx (by linarith) (by norm_num)
    linarith [mul_le_mul_of_nonneg_left h₀ hx.le,
      mul_le_mul_of_nonneg_left h₁ (show 0 ≤ y by linarith)]
  refine gap_of (E:=(0.4:ℝ)^2) (by norm_num : (0:ℝ) < 2.9) ?_ ?_ (by norm_num) ?_
  · exact ratio_lower hs hs' hp le_rfl le_rfl hx hx' (by norm_num) (by norm_num) sinh16
  · exact (pow_le_pow_left₀ (ratio_nonneg hs (by linarith : 0 < y) _) h₂ 2).trans_eq
      (mul_pow _ _ _)
  · have he : Real.exp (2*0.68) ≤ 3.90 := by apply exp_hi 2 <;> norm_num [taylor]
    linarith

theorem third_boost {m a b : ℕ} (hm : 108 ≤ m) (ha : a < m) (hb : b ≤ a)
    (hab : 0.6 ≤ (a:ℝ)/m*((b:ℝ)/m)) {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1) :
    0.51*m ≤ loss m a b s π := by
  have hm₀ : 0 < m := by omega
  have hn : 0 < (m:ℝ) := by positivity
  have ha₁ : (a:ℝ)/m ≤ 1 := (div_le_one hn).mpr (by exact_mod_cast ha.le)
  have hb₁ : (b:ℝ)/m ≤ 1 := (div_le_one hn).mpr (by exact_mod_cast (hb.trans ha.le))
  have ha' := hab.trans (mul_le_of_le_one_right (by positivity) hb₁)
  have hb' := hab.trans (mul_le_of_le_one_left (by positivity) ha₁)
  have hcut : m/3 ≤ b := by
    have hx : 5*m ≤ 9*b := by
      exact_mod_cast (show 5*(m:ℝ) ≤ 9*b by linarith [(le_div_iff₀ hn).mp hb'])
    omega
  have h : (∑ j ∈ range m, (0.442 + (if j < m/3 then 0.238 else 0))) ≤ loss m a b s π := by
    refine sum_le_sum fun j hj => ?_
    have h₁ := stepX_range (mem_range.mp hj)
    split
    · rename_i hh
      have hx : stepX m j ≤ 1/3 := by
        rw [stepX,div_le_div_iff₀ hn (by norm_num),one_mul]
        exact_mod_cast (show (j+1)*3 ≤ m by omega)
      have hy : 1.6 ≤ stepY m a b j := by
        rw [stepY_eq hm₀,ite_eq_left (show j < b by omega)]
        linarith [h₁.1]
      exact le_trans (by norm_num) (pi_lift hs hs' h₁.1 hx hy)
    · rename_i hh
      have hx : 1/3 ≤ stepX m j := by
        rw [stepX,div_le_div_iff₀ (by norm_num) hn,one_mul]
        exact_mod_cast (show m ≤ (j+1)*3 by omega)
      rw [add_zero]
      exact pi_right hs hs' hx h₁.2 (stepY_ge hm₀ a b j)
  have hf : (range m).filter (fun j => j < m/3) = range (m/3) := by
    ext j; simp only [mem_filter,mem_range]; omega
  rw [sum_add_distrib,← sum_filter,hf,sum_const,sum_const,card_range,card_range,
    nsmul_eq_mul,nsmul_eq_mul] at h
  have he : (m:ℝ) ≤ ((m/3:ℕ):ℝ)*3+2 := by
    exact_mod_cast (show m ≤ m/3*3+2 by omega)
  linarith [show (108:ℝ) ≤ m by exact_mod_cast hm]

end Narayana.Arc
