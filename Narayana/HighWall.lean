module

public import Narayana.FirstBlock
public import Narayana.WallUpper

@[expose] public section

noncomputable section
namespace Narayana.Wing
open Finset Real MeasureTheory Arc
open scoped Topology

/-! Exponential envelope on the numerator factors. -/
variable {m a b : ℕ} {u M t x y : ℝ}

theorem log_envelope (hx : 0 ≤ x) (hx' : x ≤ 0.424) :
    Real.log (1+x) - Real.log (1-x) ≤ 2*x+0.85*x^3 := by
  let g := fun z => 2*z+0.85*z^3 - (Real.log (1+z) - Real.log (1-z))
  have he : g 0 ≤ g x := by
    apply increasing hx
    intro z hz
    have hp := hz.1
    have hu := hz.2.trans hx'
    have hm : 0 < 1-z := by linarith
    have hd := hasDerivAt_id' z
    refine ⟨_,((hd.const_mul 2).fun_add ((hd.fun_pow 3).const_mul 0.85)).fun_sub
      (((hd.const_add 1).log (by linarith)).fun_sub ((hd.const_sub 1).log hm.ne')),?_⟩
    norm_num
    field_simp
    have hv := pow_le_pow_left₀ hp hu 2
    linarith [mul_le_mul_of_nonneg_left hv (sq_nonneg z),sq_nonneg z]
  simpa [g,sub_nonneg] using he

theorem wall_max (t : ℝ) (hx : 0.86 ≤ x) (hy : x ≤ y) :
    ell t y ≤ 2*Real.exp (-x)+0.85*Real.exp (-3*x) := by
  have hp : 0 < y := by linarith
  have he : Real.exp (-0.86) ≤ 0.424 := by apply exp_hi 1 <;> norm_num [taylor]
  have hh := Real.exp_le_exp.mpr (neg_le_neg hy)
  have hz := hh.trans ((Real.exp_le_exp.mpr (neg_le_neg hx)).trans he)
  refine (osc_wall hp t).trans ?_
  rw [wall_log hp]
  refine (log_envelope (Real.exp_pos _).le hz).trans ?_
  rw [← Real.exp_natCast_mul]
  push_cast
  exact add_le_add (mul_le_mul_of_nonneg_left hh (by norm_num))
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num))

theorem large_wall (t : ℝ) (hx : 2 ≤ x) (hy : x ≤ y) :
    ell t y ≤ 2.02*Real.exp (-x) := by
  have h : Real.exp (-4) ≤ 0.02 := by apply exp_hi 4 <;> norm_num [taylor]
  have he : Real.exp (-3*x) ≤ Real.exp (-x)*0.02 := by
    rw [show -3*x = -x+ -(2*x) by ring,Real.exp_add]
    exact mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr (by linarith : -(2*x) ≤ -4)).trans h)
      (Real.exp_pos _).le
  linarith [wall_max t (by linarith : 0.86 ≤ x) hy,Real.exp_pos (-x)]

theorem Scale.large_numer (r : Scale m a b u M) (hu : 2 ≤ u) (t : ℝ) :
    (∑ j ∈ range m, ell t (numer m a b u j)) ≤ 2.02*Real.exp (-u)*M := by
  have hh := exp_grid (c:=1) one_pos r.Mp m
  rw [div_one] at hh
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2.02*Real.exp (-u)))
  rw [Finset.mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [mul_assoc,neg_one_mul,← Real.exp_add,show -u+ -grid M j= -(u+grid M j) by ring]
  exact large_wall t (by linarith [grid_pos r.Mp j]) (r.gridY j)

def allowance (x : ℝ) :=
  2*((Real.exp (-x)-Real.exp (-2*x))/x) + 0.85*(Real.exp (-3*x)/(3*x))

theorem num_allow (hm : 0 < m) (a b : ℕ) (hx : 0.86 ≤ x) (hu : x ≤ u) (t : ℝ) :
    (∑ j ∈ range m, osc u t (stepY m a b j)) ≤ allowance x * m := by
  have hp : 0 < x := by linarith
  have h₁ := exp_sum_le hm hp
  have h₂ := exp_sum_le hm (show 0 < 3*x by positivity)
  have h₃ := div_le_div_of_nonneg_right
    (sub_le_self (Real.exp (-(3*x))) (Real.exp_pos (-2*(3*x))).le)
    (by positivity : 0 ≤ 3*x)
  have h₄ := h₂.trans (mul_le_mul_of_nonneg_right h₃ (Nat.cast_nonneg _))
  rw [allowance,add_mul,mul_assoc 2,mul_assoc 0.85,neg_mul (3:ℝ)]
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left h₄ (by norm_num : (0:ℝ) ≤ 0.85)))
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun j hj => ?_
  have hy := stepY_ge hm a b j
  have he := (stepX_range (mem_range.mp hj)).1
  have hv : x*(1+stepX m j) ≤ u*stepY m a b j := by gcongr; linarith
  have hh := wall_max (t/u) (by nlinarith : 0.86 ≤ x*(1+stepX m j)) hv
  have hu' : 0 < u := by linarith
  rw [ell,osc,ratio,one_mul,← mul_assoc,div_mul_cancel₀ _ hu'.ne'] at hh
  convert! hh using 1
  ring_nf

end Narayana.Wing
