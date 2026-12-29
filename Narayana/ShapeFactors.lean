module

public import Narayana.Radial
public import Narayana.SineScale

@[expose] public section

noncomputable section
namespace Narayana.Wing
open Finset Real MeasureTheory Arc
open scoped Topology

/-! Scalar estimates for the second and third cumulants of a geometric series. -/
variable {x y z : ℝ}

def f₂ (x : ℝ) := (x/2 / sinh (x/2))^2
def f₃ (x : ℝ) := cothTerm x * f₂ x
def defect (x : ℝ) := 1 - f₂ x

theorem sinh_cubic (hx : 0 ≤ x) : x + x^3/6 ≤ sinh x := by
  have h₁ {t : ℝ} (ht : 0 ≤ t) : 1 + t^2/2 ≤ cosh t := by
    let f := fun v => cosh v - (1+v^2/2)
    have he : f 0 ≤ f t := by
      apply increasing ht
      intro y hy
      refine ⟨_,(Real.hasDerivAt_cosh y).fun_sub
        ((((hasDerivAt_id' y).fun_pow 2).div_const 2).const_add 1),?_⟩
      norm_num
      exact hy.1
    simpa [f] using he
  let g := fun v => sinh v - (v+v^3/6)
  have he : g 0 ≤ g x := by
    apply increasing hx
    intro y hy
    have hd := hasDerivAt_id' y
    refine ⟨_,(Real.hasDerivAt_sinh y).fun_sub (hd.fun_add ((hd.fun_pow 3).div_const 6)),?_⟩
    norm_num
    linarith [h₁ hy.1]
  simpa [g] using he

theorem sinh_four (hx : 0 ≤ x) : x^2+x^4/3 ≤ sinh x ^ 2 := by
  linarith [pow_le_pow_left₀ (by positivity) (sinh_cubic hx) 2,show 0 ≤ x^6 by positivity]

theorem sinh_three (hx : 0 ≤ x) : x^3*cosh x ≤ sinh x ^ 3 := by
  let f := fun t => sinh t ^ 3 - t^3*cosh t
  have he : f 0 ≤ f x := by
    apply increasing hx
    intro t ht
    have ht' := ht.1
    refine ⟨_,((Real.hasDerivAt_sinh t).fun_pow 3).fun_sub
      (((hasDerivAt_id' t).fun_pow 3).fun_mul (Real.hasDerivAt_cosh t)),?_⟩
    norm_num
    linarith [mul_le_mul_of_nonneg_right (sinh_four ht') (Real.cosh_pos t).le,
      mul_le_mul_of_nonneg_left (sinh_le_xcosh ht') (show 0 ≤ t^3 by positivity)]
  simpa [f,sub_nonneg] using he

theorem sinh_square (hx : 0 ≤ x) : sinh x ^ 2 * (1-x^2/3) ≤ x^2 := by
  let g := fun t => t - sinh t*cosh t + t*sinh t^2/3 + t^2*sinh t*cosh t/3
  have hg {z : ℝ} (hz : 0 ≤ z) : 0 ≤ g z := by
    have he : g 0 ≤ g z := by
      apply increasing hz
      intro t ht
      have h₀ := ht.1
      have hs := Real.sinh_nonneg_iff.mpr h₀
      have hd := hasDerivAt_id' t
      have ha := Real.hasDerivAt_sinh t
      have hb := Real.hasDerivAt_cosh t
      refine ⟨_,((hd.fun_sub (ha.fun_mul hb)).fun_add
        ((hd.fun_mul (ha.fun_pow 2)).div_const 3)).fun_add
        ((((hd.fun_pow 2).fun_mul ha).fun_mul hb).div_const 3),?_⟩
      norm_num
      have hsc := sinh_le_xcosh h₀
      have hq := pow_le_pow_left₀ hs hsc 2
      rw [mul_pow] at hq
      linarith [Real.cosh_sq t,mul_le_mul_of_nonneg_left hsc hs,
        mul_nonneg (sq_nonneg t) (sq_nonneg (sinh t))]
    simpa [g] using he
  let f := fun t => t^2 - sinh t ^ 2 * (1-t^2/3)
  have he : f 0 ≤ f x := by
    apply increasing hx
    intro t ht
    have hd := (hasDerivAt_id' t).fun_pow 2
    refine ⟨_,hd.fun_sub (((Real.hasDerivAt_sinh t).fun_pow 2).fun_mul
      ((hd.div_const 3).const_sub 1)),?_⟩
    have hh := hg ht.1
    unfold g at hh
    norm_num
    linarith
  simpa [f,sub_nonneg] using he

theorem f₂_pos (hx : 0 < x) : 0 < f₂ x := by
  have := Real.sinh_pos_iff.mpr (show 0 < x/2 by positivity)
  unfold f₂
  positivity

theorem f₂_dec (hx : 0 < x) (hy : x ≤ y) : f₂ y ≤ f₂ x := by
  have ha := Real.sinh_pos_iff.mpr (show 0 < x/2 by positivity)
  have hb := Real.sinh_pos_iff.mpr (show 0 < y/2 by linarith)
  unfold f₂
  apply pow_le_pow_left₀ (by have := hx.trans_le hy; positivity)
  rw [div_le_div_iff₀ hb ha]
  exact (mul_comm _ _).le.trans
    ((sinh_scale (show 0 < x/2 by positivity) (show x/2 ≤ y/2 by linarith)).trans_eq (mul_comm _ _))

theorem f₂_f₃ (hx : 0 < x) : f₂ x ≤ f₃ x := by
  have hs := Real.sinh_pos_iff.mpr (show 0 < x/2 by positivity)
  have hc : 1 ≤ cothTerm x := by
    rw [cothTerm,le_div_iff₀ hs,one_mul]
    exact sinh_le_xcosh (by positivity)
  exact le_mul_of_one_le_left (f₂_pos hx).le hc

theorem f₃_le (hx : 0 < x) : f₃ x ≤ 1 := by
  have hs := Real.sinh_pos_iff.mpr (show 0 < x/2 by positivity)
  rw [f₃,cothTerm,f₂]
  field_simp
  linarith [sinh_three (show 0 ≤ x/2 by positivity)]

theorem f₂_le (hx : 0 < x) : f₂ x ≤ 1 := (f₂_f₃ hx).trans (f₃_le hx)
theorem defect_nn (hx : 0 < x) : 0 ≤ defect x := sub_nonneg.mpr (f₂_le hx)
theorem defect_le (hx : 0 < x) : defect x ≤ 1 := sub_le_self _ (f₂_pos hx).le

theorem defect_upper (hx : 0 < x) : defect x ≤ x^2/12 := by
  have hs := Real.sinh_pos_iff.mpr (show 0 < x/2 by positivity)
  rw [defect,f₂,div_pow,sub_le_comm,le_div_iff₀ (by positivity)]
  linarith [sinh_square (show 0 ≤ x/2 by positivity)]

theorem defect_bound (hx : 0 < x) : f₂ x * (x^2/12) ≤ defect x := by
  have hs := Real.sinh_pos_iff.mpr (show 0 < x/2 by positivity)
  rw [defect,f₂]
  field_simp
  linarith [sinh_four (show 0 ≤ x/2 by positivity)]

theorem defect_lower (hx : 0 < x) : x^2/(12+x^2) ≤ defect x := by
  have hh := defect_bound hx
  rw [div_le_iff₀ (by positivity)]
  unfold defect at hh ⊢
  linarith

end Narayana.Wing
