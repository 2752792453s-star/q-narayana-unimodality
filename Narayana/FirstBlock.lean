module

public import Narayana.Phase

@[expose] public section

noncomputable section
namespace Narayana.Wing
open Finset Real MeasureTheory Arc
open scoped Topology

/-! The second group is a Gaussian polynomial with nonnegative
coefficients. Its attenuation is nonnegative at every angle. -/

variable {m a b : ℕ} {u M t : ℝ}

def numer (m a b : ℕ) (u : ℝ) (j : ℕ) := yy m a b u (.inl j)
def strip (m a b : ℕ) (u M t : ℝ) :=
  ∑ j ∈ range m, (ell t (grid M j) - ell t (numer m a b u j))

theorem grid_pos (hM : 0 < M) (j : ℕ) : 0 < grid M j := by unfold grid; positivity

theorem Scale.grid_le (r : Scale m a b u M) {j : ℕ} (hj : j < m) : grid M j ≤ u := by
  rw [grid,div_le_iff₀ r.Mp,← r.eq]
  exact_mod_cast hj

theorem Scale.grid_numer (r : Scale m a b u M) (j : ℕ) :
    grid M j ≤ numer m a b u j := by
  exact le_trans (le_add_of_nonneg_left r.up.le) (r.gridY j)

theorem Scale.num_pos (r : Scale m a b u M) (j : ℕ) :
    0 < numer m a b u j := (grid_pos r.Mp j).trans_le (r.grid_numer j)

theorem simple_polar {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (t : ℝ) :
    ‖pair x y (pt 1 t) / pair x y 1‖ = Real.exp (-(ell t x-ell t y)) := by
  rw [pair_polar hx hy,Complex.norm_exp,pt_re,neg_sub]

theorem Scale.second (r : Scale m a b u M) (t : ℝ) :
    0 ≤ ∑ j ∈ range b, (ell t (xx m u (.inr j)) - ell t (yy m a b u (.inr j))) := by
  let R := fun j w => pair (xx m u (.inr j)) (yy m a b u (.inr j)) w
  have he (w : ℂ) (hw : 0 < w.re) : (∏ j ∈ range b, R j w) = center M (a*b) (G a b) w := by
    rw [G_prod _ r.Mp hw]
    refine prod_congr rfl fun j _ => ?_
    have hu := r.up
    have hM := r.Mp
    have hy : yy m a b u (.inr j) = ((a+(j+1):ℕ):ℝ)/M := by
      simp only [yy,rightEnd,r.eq]
      field_simp
    unfold R
    rw [hy,r.grid₂]; rfl
  have ht : (∏ j ∈ range b, ‖R j (pt 1 t) / R j 1‖) ≤ 1 := by
    rw [← norm_prod,prod_div_distrib,he _ (by simp),he _ (by simp),norm_div]
    have hn : center M (a*b) (G a b) 1 ≠ 0 := by
      rw [← he _ (by simp)]
      refine prod_ne_zero_iff.mpr fun j hj => ?_
      have hi : Sum.inr j ∈ keys m b := by simpa [keys] using hj
      exact pair_ne (r.toBase.xpos r.up hi) (r.toBase.ypos r.up hi) (by simp)
    rw [div_le_one (norm_pos_iff.mpr hn)]
    have hh : ‖center M (a*b) (G a b) (1:ℂ)‖ = axis M (a*b) (G a b) 1 := by
      simpa using (show ‖center M (a*b) (G a b) ((1:ℝ):ℂ)‖ = axis M (a*b) (G a b) 1 by
        rw [center_axis,Complex.norm_real,Real.norm_eq_abs,
          abs_of_pos (axis_pos (G_shape _ _) (by simp [G_const]))])
    rw [hh]
    exact center_le (G_shape a b) M 1 t
  rw [← neg_nonpos,← Real.exp_le_one_iff,← Finset.sum_neg_distrib,Real.exp_sum]
  refine le_trans (le_of_eq (prod_congr rfl fun j hj => ?_)) ht
  have hi : Sum.inr j ∈ keys m b := by simpa [keys] using hj
  exact (simple_polar (r.toBase.xpos r.up hi) (r.toBase.ypos r.up hi) t).symm

theorem Scale.strip_le (r : Scale m a b u M) (t : ℝ) : strip m a b u M t ≤ fall m a b u t := by
  rw [fall,bracket,keys,sum_disjSum]
  simp only [r.grid₁]
  exact le_add_of_nonneg_right (r.second t)

theorem Scale.raw (r : Scale m a b u M) (t : ℝ) :
    (∑ j ∈ range m, ell t (grid M j)) - (∑ j ∈ range m, ell t (numer m a b u j)) ≤
      fall m a b u t := by rw [← sum_sub_distrib]; exact r.strip_le t

theorem Scale.long (r : Scale m a b u M) (t : ℝ) :
    loss m a b u (u*t) ≤ fall m a b u t := by
  refine le_trans (le_of_eq ?_) (r.strip_le t)
  rw [loss,strip]
  refine sum_congr rfl fun j _ => ?_
  rw [← r.grid₁]
  change osc u (u*t) (stepX m j) - osc u (u*t) (stepY m a b j) =
    osc 1 t (u*stepX m j) - osc 1 t (u*stepY m a b j)
  have he (x : ℝ) : osc u (u*t) x = osc 1 t (u*x) := by
    rw [osc,osc,ratio,ratio,one_mul,show u*t*x=t*(u*x) by ring]
  rw [he,he]

end Narayana.Wing
