module

public import Narayana.JoinConstants

@[expose] public section

noncomputable section
namespace Narayana.Arc
open Finset Real MeasureTheory
open scoped Topology

/-! Path 2. Concavity of the log bound is avoided by applying
convexity to each exponential after cross-multiplication. -/

theorem dec_ratio {s t x y : ℝ} (hs : 0 < s) (ht : 1.3 ≤ t) (ht' : t ≤ π)
    (hx : 0 < x) (hx' : x ≤ 1) (hy : 1+x ≤ y) :
    ratio s t y^2 ≤ Real.exp (cap x) * ratio s t x^2 := by
  have ht0 : 0 < t := by linarith
  have hy0 : 0 < y := by linarith
  have hxy : x ≤ y := by linarith
  have hn := ratio_nonneg hs hy0 t
  by_cases e : π ≤ t*y/2
  · have h₁ := pow_le_pow_left₀ hn (ratio_half hs ht0 ht' hx hx' hxy e) 2
    rw [mul_pow] at h₁
    exact h₁.trans (mul_le_mul_of_nonneg_right
      (le_trans (by unfold cap; linarith) (Real.add_one_le_exp _)) (sq_nonneg _))
  let A := t*x/2
  let B := t*y/2
  have hA : 0 < A := by unfold A; positivity
  have hB : A ≤ B := by unfold A B; gcongr
  have hB' : B ≤ π := le_of_not_ge e
  have he : x*|sin (t*y/2)| ≤ y*|sin (t*x/2)| * Real.exp (-(B^2-A^2)/6) := by
    rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (hA.le.trans hB) hB'),
      abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hA.le (hB.trans hB'))]
    apply le_of_mul_le_mul_left _ ht0
    have h := sin_decay hA hB hB'
    unfold A B at *
    linarith
  have h₁ := pow_le_pow_left₀ hn (ratio_upper hs hx hxy (Real.exp_pos _).le he) 2
  rw [mul_pow, ← Real.exp_natCast_mul] at h₁
  apply h₁.trans
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply Real.exp_le_exp.mpr
  have h₂ : 1+2*x ≤ y^2-x^2 := by nlinarith [pow_le_pow_left₀ (by positivity) hy 2]
  have h₃ : 1.69 ≤ t^2 := by nlinarith
  have h₄ := mul_le_mul h₃ h₂ (by linarith) (sq_nonneg t)
  unfold A B cap
  push_cast
  linarith

theorem second_gap {s t x y : ℝ} (hs : 0 < s) (hs' : s ≤ 0.86) (ht : 1.3 ≤ t) (ht' : t ≤ π)
    (hx : 0 < x) (hx' : x ≤ 1) (hy : 1+x ≤ y) : ramp x ≤ osc s t x - osc s t y := by
  exact gap_of (by norm_num : (0:ℝ) < 1.35)
    (ratio_lower hs hs' (by norm_num) ht ht' hx hx' le_rfl (by norm_num) sinh43)
    (dec_ratio hs ht ht' hx hx' hy) (by unfold ramp; positivity) (chord_log hx.le hx')

theorem grid_sum (n : ℕ) : (∑ j ∈ range n, ((j+1:ℕ):ℝ)) = (n:ℝ)*(n+1)/2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih]; push_cast; ring

theorem second_loss {m : ℕ} (hm : 0 < m) (a b : ℕ) {s t : ℝ} (hs : 0 < s)
    (hs' : s ≤ 0.86) (ht : 1.3 ≤ t) (ht' : t ≤ π) : 0.083*m ≤ loss m a b s t := by
  have hn : 0 < (m:ℝ) := by positivity
  have h : (∑ j ∈ range m, ramp (stepX m j)) ≤ loss m a b s t := by
    refine sum_le_sum fun j hj => ?_
    have h₁ := stepX_range (mem_range.mp hj)
    exact second_gap hs hs' ht ht' h₁.1 h₁.2 (stepY_ge hm _ _ _)
  refine le_trans ?_ h
  simp only [ramp,stepX,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← Finset.mul_sum,
    ← Finset.sum_div,grid_sum]
  rw [show (m:ℝ)*(m+1)/2/m = ((m:ℝ)+1)/2 by field_simp]
  linarith

/-! The second leg needs extra decay when the saddle is very close to the axis. -/

theorem sinh10 : 6.9 * sinh (0.2*1/2) ≤ sin (1.6*1/2) := by
  have h₁ : Real.exp 0.1 ≤ 1.106 := by apply exp_hi 1 <;> norm_num [taylor]
  have h₂ : 0.904 ≤ Real.exp (-0.1) := by apply exp_lo 1 <;> norm_num [taylor]
  rw [show (0.2:ℝ)*1/2=0.1 by norm_num,Real.sinh_eq]
  linarith [sin_lower3 (show (0:ℝ) ≤ 1.6*1/2 by norm_num)]

def rampThin (x : ℝ) := 0.1 + 0.2*x
def capThin (x : ℝ) := -2.56*(1+2*x)/12

theorem chord_thin {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    Real.exp (2*rampThin x) * (1+Real.exp (capThin x)*6.9^2) ≤ 1+6.9^2 := by
  have e₁ : Real.exp 0.2 ≤ 1.222 := by apply exp_hi 1 <;> norm_num [taylor]
  have e₂ : Real.exp (0.2+0.4) ≤ 1.823 := by apply exp_hi 1 <;> norm_num [taylor]
  have e₃ : Real.exp (0.2-2.56/12) ≤ 0.987 := by apply exp_hi 1 <;> norm_num [taylor]
  have e₄ : Real.exp (0.2-2.56/12+(0.4-2.56/6)) ≤ 0.961 := by
    apply exp_hi 1 <;> norm_num [taylor]
  have bound {a b A B : ℝ} (ha : Real.exp a ≤ A) (hb : Real.exp (a+b) ≤ B) :
      Real.exp (a+b*x) ≤ (1-x)*A+x*B := by
    exact (chord_exp hx hx' a b).trans
      (add_le_add (mul_le_mul_of_nonneg_left ha (by linarith)) (mul_le_mul_of_nonneg_left hb hx))
  have h₁ := bound e₁ e₂
  have h₂ := bound e₃ e₄
  rw [mul_add,mul_one,← mul_assoc,← Real.exp_add,
    show 2*rampThin x+capThin x=0.2-2.56/12+(0.4-2.56/6)*x by unfold rampThin capThin; ring,
    show 2*rampThin x=0.2+0.4*x by unfold rampThin; ring]
  linarith

theorem dec_thin {s t x y : ℝ} (hs : 0 < s) (ht : 1.6 ≤ t) (ht' : t ≤ π)
    (hx : 0 < x) (hx' : x ≤ 1) (hy : 1+x ≤ y) :
    ratio s t y^2 ≤ Real.exp (capThin x) * ratio s t x^2 := by
  have ht0 : 0 < t := by linarith
  have hy0 : 0 < y := by linarith
  have hxy : x ≤ y := by linarith
  have hn := ratio_nonneg hs hy0 t
  by_cases e : π ≤ t*y/2
  · have h₁ := pow_le_pow_left₀ hn (ratio_half hs ht0 ht' hx hx' hxy e) 2
    rw [mul_pow] at h₁
    exact h₁.trans (mul_le_mul_of_nonneg_right
      (le_trans (by unfold capThin; linarith) (Real.add_one_le_exp _)) (sq_nonneg _))
  let A := t*x/2
  let B := t*y/2
  have hA : 0 < A := by unfold A; positivity
  have hB : A ≤ B := by unfold A B; gcongr
  have hB' : B ≤ π := le_of_not_ge e
  have he : x*|sin (t*y/2)| ≤ y*|sin (t*x/2)| * Real.exp (-(B^2-A^2)/6) := by
    rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (hA.le.trans hB) hB'),
      abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hA.le (hB.trans hB'))]
    apply le_of_mul_le_mul_left _ ht0
    have h := sin_decay hA hB hB'
    unfold A B at *
    linarith
  have h₁ := pow_le_pow_left₀ hn (ratio_upper hs hx hxy (Real.exp_pos _).le he) 2
  rw [mul_pow, ← Real.exp_natCast_mul] at h₁
  apply h₁.trans
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply Real.exp_le_exp.mpr
  have h₂ : 1+2*x ≤ y^2-x^2 := by nlinarith [pow_le_pow_left₀ (by positivity) hy 2]
  have h₃ : 2.56 ≤ t^2 := by nlinarith
  have h₄ := mul_le_mul h₃ h₂ (by linarith) (sq_nonneg t)
  unfold A B capThin
  push_cast
  linarith

theorem gap_thin {s t x y : ℝ} (hs : 0 < s) (hs' : s ≤ 0.2) (ht : 1.6 ≤ t) (ht' : t ≤ π)
    (hx : 0 < x) (hx' : x ≤ 1) (hy : 1+x ≤ y) : rampThin x ≤ osc s t x - osc s t y := by
  exact gap_of (by norm_num : (0:ℝ) < 6.9)
    (ratio_lower hs hs' (by norm_num) ht ht' hx hx' le_rfl (by norm_num) sinh10)
    (dec_thin hs ht ht' hx hx' hy) (by unfold rampThin; positivity) (chord_thin hx.le hx')

theorem second_thin {m : ℕ} (hm : 0 < m) (a b : ℕ) {s t : ℝ} (hs : 0 < s)
    (hs' : s ≤ 0.2) (ht : 1.6 ≤ t) (ht' : t ≤ π) : 0.2*m ≤ loss m a b s t := by
  have hn : 0 < (m:ℝ) := by positivity
  have h : (∑ j ∈ range m, rampThin (stepX m j)) ≤ loss m a b s t := by
    refine sum_le_sum fun j hj => ?_
    have h₁ := stepX_range (mem_range.mp hj)
    exact gap_thin hs hs' ht ht' h₁.1 h₁.2 (stepY_ge hm _ _ _)
  refine le_trans ?_ h
  simp only [rampThin,stepX,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← Finset.mul_sum,
    ← Finset.sum_div,grid_sum]
  rw [show (m:ℝ)*(m+1)/2/m = ((m:ℝ)+1)/2 by field_simp]
  linarith



end Narayana.Arc
