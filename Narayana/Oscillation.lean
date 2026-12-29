module

public import Narayana.Pairing

@[expose] public section

noncomputable section
namespace Narayana.Arc
open Finset Real MeasureTheory
open scoped Topology

/-! Modulus estimates for the product. The second block is a Gaussian
polynomial with nonnegative coefficients. -/

def ratio (s t x : ℝ) : ℝ := |sin (t*x/2)|/sinh (s*x/2)
def osc (s t x : ℝ) := Real.log (1+ratio s t x^2)/2

theorem osc_nonneg (s t x : ℝ) : 0 ≤ osc s t x :=
  div_nonneg (Real.log_nonneg (le_add_of_nonneg_right (sq_nonneg _))) (by norm_num)

theorem ratio_nonneg {s x : ℝ} (hs : 0 < s) (hx : 0 < x) (t : ℝ) : 0 ≤ ratio s t x :=
  div_nonneg (abs_nonneg _) (Real.sinh_nonneg_iff.mpr (by positivity))

theorem sh_norm {s x : ℝ} (hs : 0 < s) (hx : 0 < x) (t : ℝ) :
    ‖sh x (pt s t)‖ = ‖sh x s‖ * Real.exp (osc s t x) := by
  have hp : 0 < sinh (s*x/2) := Real.sinh_pos_iff.mpr (by positivity)
  rw [sh_axis,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,sh_pt,
    osc,Real.exp_half,Real.exp_log (by positivity)]
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [norm_sinh_pt,mul_pow,Real.sq_sqrt (by positivity),ratio,div_pow,sq_abs,mul_add,
    mul_one,mul_div_cancel₀ _ (pow_ne_zero 2 hp.ne')]

theorem pair_norm {s x y : ℝ} (hs : 0 < s) (hx : 0 < x) (hy : 0 < y) (t : ℝ) :
    ‖pair x y (pt s t)‖ = ‖pair x y s‖ * Real.exp (-(osc s t x-osc s t y)) := by
  rw [pair,pair,norm_div,norm_div,sh_norm hs hx,sh_norm hs hy,neg_sub,Real.exp_sub,
    mul_div_mul_comm]

def stepX (m j : ℕ) : ℝ := ((j+1:ℕ):ℝ)/m
def stepY (m a b j : ℕ) : ℝ := (first m a b j:ℝ)/m
def loss (m a b : ℕ) (s t : ℝ) :=
  ∑ j ∈ range m, (osc s t (stepX m j)-osc s t (stepY m a b j))

theorem stepX_range {m j : ℕ} (hj : j < m) : 0 < stepX m j ∧ stepX m j ≤ 1 := by
  have hn : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  unfold stepX
  rw [div_le_iff₀ hn,one_mul]
  exact ⟨by positivity,by exact_mod_cast hj⟩

theorem stepY_eq {m : ℕ} (hm : 0 < m) (a b j : ℕ) :
    stepY m a b j = 1 + stepX m j + (if j < b then (a:ℝ)/m else 0) := by
  have hn : 0 < (m:ℝ) := by exact_mod_cast hm
  unfold stepY stepX first
  split <;> push_cast <;> field_simp
  ring

theorem stepY_ge {m : ℕ} (hm : 0 < m) (a b j : ℕ) :
    1 + stepX m j ≤ stepY m a b j := by
  rw [stepY_eq hm]
  split <;> exact le_add_of_nonneg_right (by positivity)

theorem block_norm {m : ℕ} (hm : 0 < m) (a b : ℕ) {s : ℝ} (hs : 0 < s) (t : ℝ) :
    ‖block₁ m a b (pt s t)‖ = ‖block₁ m a b s‖ * Real.exp (-loss m a b s t) := by
  rw [block₁,block₁,norm_prod,norm_prod,loss,← Finset.sum_neg_distrib,Real.exp_sum,
    ← prod_mul_distrib]
  refine prod_congr rfl fun j hj => ?_
  have hx := (stepX_range (mem_range.mp hj)).1
  have hy : 0 < stepY m a b j := by linarith [stepY_ge hm a b j]
  exact pair_norm hs hx hy t

theorem block₂_bound {m : ℕ} (hm : 0 < m) (a b : ℕ) {s : ℝ} (hs : 0 < s) (t : ℝ) :
    ‖block₂ m a b (pt s t)‖ ≤ ‖block₂ m a b s‖ := by
  have hn : 0 < (m:ℝ) := by positivity
  have hp : 0 < axis m (a*b) (G a b) s :=
    axis_pos (G_shape a b) (by simp [G_const])
  rw [block₂,block₂,← G_prod _ hn (show 0 < (pt s t).re by simpa),
    ← G_prod _ hn (show 0 < (s:ℂ).re from hs),center_axis,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
  exact center_le (G_shape a b) _ _ _

def H (m a b : ℕ) := center m (D m a b) (P m a b)

theorem H_axis_ne (m a b : ℕ) (s : ℝ) : H m a b s ≠ 0 := by
  rw [H,center_axis]
  exact Complex.ofReal_ne_zero.mpr (axis_pos (P_shape _ _ _) (by simp [P_const])).ne'

theorem loss_ratio {m a b : ℕ} (hm : 0 < m) (hb : b ≤ m) {s : ℝ} (hs : 0 < s) (t : ℝ) :
    ‖H m a b (pt s t)‖ / ‖H m a b s‖ ≤ Real.exp (-loss m a b s t) := by
  rw [div_le_iff₀ (norm_pos_iff.mpr (H_axis_ne _ _ _ _)),H,
      P_prod hm (by simpa : 0 < (pt s t).re) hb,P_prod hm (show 0 < (s:ℂ).re from hs) hb,
      norm_mul, norm_mul, block_norm hm _ _ hs]
  rw [mul_comm _ (Real.exp _),mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (block₂_bound hm a b hs t)
    (norm_nonneg _)) (Real.exp_pos _).le

end Narayana.Arc
