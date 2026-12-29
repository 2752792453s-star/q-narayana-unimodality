module

public import Narayana.FirstBlock
public import Narayana.Second

@[expose] public section

noncomputable section
namespace Narayana.Wing
open Finset Real MeasureTheory Arc
open scoped Topology

/-! Aggregate defect estimates for 0.86 ≤ u ≤ 2.
For the lower bound on the second block we can replace a by b. -/
variable {m a b : ℕ} {u M : ℝ}

def sqSum (x : ℝ) := x^3/3 + x^2/2 + x/6
def plusSum (x : ℝ) := sqSum x + 2*x^3+x^2

theorem sq_formula (n : ℕ) :
    (∑ j ∈ range n, ((j+1:ℕ):ℝ)^2) = sqSum n := by
  induction n with
  | zero => simp [sqSum]
  | succ n ih =>
    rw [sum_range_succ,ih]
    unfold sqSum
    push_cast
    ring

theorem plus_formula (n : ℕ) :
    (∑ j ∈ range n, ((n:ℝ)+((j+1:ℕ):ℝ))^2) = plusSum n := by
  have he (x : ℝ) : ((n:ℝ)+x)^2 = (n:ℝ)^2 + 2*n*x + x^2 := by ring
  simp only [he,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← mul_sum,grid_sum,sq_formula]
  unfold plusSum
  ring

theorem square_ratio {x y : ℝ} (hx : 108 ≤ x) (hy : 0 ≤ y) (h : y ≤ x) :
    sqSum x + sqSum y ≤ 0.15 * (plusSum x + plusSum y) := by
  have hp : 0 < x := by linarith
  unfold plusSum sqSum
  linarith [pow_le_pow_left₀ hy h 2,show 0 ≤ y^3 by positivity,
    mul_le_mul_of_nonneg_right hx hp.le,mul_le_mul_of_nonneg_right hx (sq_nonneg x)]

theorem Scale.totalX_le (r : Scale m a b u M) :
    totalX m b u ≤ (sqSum m + sqSum b)/(12*M^2) := by
  have hh (n : ℕ) : (∑ j ∈ range n, defect (grid M j)) ≤ sqSum n/(12*M^2) := by
    rw [← sq_formula,Finset.sum_div]
    refine sum_le_sum fun j _ => ?_
    refine (defect_upper (grid_pos r.Mp j)).trans_eq ?_
    rw [grid,div_pow]
    ring
  rw [totalX,keys,sum_disjSum,add_div]
  simp only [r.grid₁,r.grid₂]
  exact add_le_add (hh _) (hh _)

theorem Scale.block_min (r : Scale m a b u M) {n : ℕ} (hn : n ≤ m)
    (y : ℕ → ℝ) (hy : ∀ j, (n:ℝ)/M + grid M j ≤ y j) :
    plusSum n/((12+4*u^2)*M^2) ≤ ∑ j ∈ range n, defect (y j) := by
  have hp := r.Mp
  have hu := r.up
  rw [← plus_formula,Finset.sum_div]
  refine sum_le_sum fun j hj => ?_
  let v := (n:ℝ)/M + grid M j
  have hv : 0 < v := add_pos_of_nonneg_of_pos (by positivity) (grid_pos hp j)
  have hv' : v ≤ 2*u := by
    have hn' : (n:ℝ)/M ≤ u := (div_le_iff₀ hp).mpr (by rw [← r.eq]; exact_mod_cast hn)
    unfold v
    linarith [r.grid_le ((mem_range.mp hj).trans_le hn)]
  calc
    _ = v^2/(12+4*u^2) := by unfold v grid; field_simp
    _ ≤ v^2/(12+v^2) := div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (by linarith [pow_le_pow_left₀ hv.le hv' 2])
    _ ≤ defect v := defect_lower hv
    _ ≤ defect (y j) := sub_le_sub_left (f₂_dec hv (hy j)) _

theorem Scale.totalY_le (r : Scale m a b u M) :
    totalY m a b u ≤ 2*m := by
  have hh := sum_le_sum (s:=keys m b) fun i hi => defect_le (r.toBase.ypos r.up hi)
  unfold totalY
  refine hh.trans ?_
  rw [keys,sum_disjSum]
  simp only [sum_const,card_range,nsmul_eq_mul,mul_one]
  linarith [show (b:ℝ) ≤ m by exact_mod_cast r.toBase.bm]

theorem Scale.totalY_ge (r : Scale m a b u M) :
    (plusSum m + plusSum b)/((12+4*u^2)*M^2) ≤ totalY m a b u := by
  have hp := r.Mp
  rw [add_div,totalY,keys,sum_disjSum]
  apply add_le_add
  · apply r.block_min le_rfl
    intro j
    rw [r.eq,mul_div_cancel_right₀ _ hp.ne']
    exact r.gridY j
  apply r.block_min r.toBase.bm
  intro j
  have hx : (b:ℝ) ≤ a := by exact_mod_cast r.ba
  have ht := r.up
  simp only [yy,rightEnd,grid,Nat.cast_add,r.eq]
  field_simp
  linarith

theorem Scale.totalY_lower (r : Scale m a b u M) :
    7/3*(m:ℝ)*u^2/(12+4*u^2) ≤ totalY m a b u := by
  have hM := r.Mp
  refine le_trans ?_ r.totalY_ge
  have hp : 7/3*(m:ℝ)^3 ≤ plusSum m + plusSum b := by
    unfold plusSum sqSum
    linarith [Nat.cast_nonneg (α:=ℝ) m,Nat.cast_nonneg (α:=ℝ) b,
      sq_nonneg (m:ℝ),sq_nonneg (b:ℝ),show 0 ≤ (b:ℝ)^3 by positivity]
  refine le_trans ?_ (div_le_div_of_nonneg_right hp (by positivity))
  rw [r.eq]
  exact le_of_eq (by field_simp)

theorem Scale.cancel_ratio (r : Scale m a b u M) :
    totalX m b u ≤ (0.15+0.05*u^2)*totalY m a b u := by
  have hp := r.Mp
  have hh := square_ratio r.toBase.mbig (Nat.cast_nonneg (α:=ℝ) b)
    (by exact_mod_cast r.toBase.bm)
  refine r.totalX_le.trans (le_trans ?_ (mul_le_mul_of_nonneg_left r.totalY_ge (by positivity)))
  refine (div_le_div_of_nonneg_right hh (by positivity : 0 ≤ 12*M^2)).trans_eq ?_
  field_simp
  ring

end Narayana.Wing
