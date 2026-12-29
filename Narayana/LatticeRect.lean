module

public import Narayana.AngleBands
public import Narayana.Attenuation

@[expose] public section

noncomputable section
namespace Narayana.Wing
open Finset Real MeasureTheory Arc
open scoped Topology

/-! When u is large keep four intervals of length floor M. -/
variable {m a b : ℕ} {u M t z x v A B : ℝ}

theorem f₂_cert (hx : 0 < x) (hv : 0 ≤ v)
    (ha : Real.exp x ≤ A) (hb : Real.exp (-x) ≤ B)
    (he : v*(A+B-2) ≤ x^2) : v ≤ f₂ x := by
  have hh : 4*sinh (x/2)^2 = Real.exp x + Real.exp (-x) - 2 := by
    have hg := Real.cosh_two_mul (x/2)
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),Real.cosh_eq,Real.cosh_sq] at hg
    linarith
  have hs := Real.sinh_pos_iff.mpr (show 0 < x/2 by positivity)
  rw [f₂,div_pow,le_div_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left (show 4*sinh (x/2)^2 ≤ A+B-2 by linarith) hv]

theorem factor_one : 0.92 ≤ f₂ 1 := by
  exact f₂_cert (A:=2.7184) (B:=0.3679) (by norm_num) (by norm_num)
    (by apply exp_hi 1 <;> norm_num [taylor]) (by apply exp_hi 1 <;> norm_num [taylor]) (by norm_num)

theorem factor_two : 0.72 ≤ f₂ 2 := by
  exact f₂_cert (A:=7.39) (B:=0.136) (by norm_num) (by norm_num)
    (by apply exp_hi 2 <;> norm_num [taylor]) (by apply exp_hi 2 <;> norm_num [taylor]) (by norm_num)

theorem factor_three : 0.495 ≤ f₂ 3 := by
  exact f₂_cert (A:=20.09) (B:=0.05) (by norm_num) (by norm_num)
    (by apply exp_hi 3 <;> norm_num [taylor]) (by apply exp_hi 3 <;> norm_num [taylor]) (by norm_num)

theorem factor_four : 0.304 ≤ f₂ 4 := by
  exact f₂_cert (A:=54.60) (B:=0.019) (by norm_num) (by norm_num)
    (by apply exp_hi 4 <;> norm_num [taylor]) (by apply exp_hi 4 <;> norm_num [taylor]) (by norm_num)

def upto (M t : ℝ) (n : ℕ) := ∑ j ∈ range n, ell t (grid M j)

theorem rectangle {k n : ℕ} (hM : 0 < M)
    (hn : (n:ℝ) ≤ M) (h₀ : 20/21*M ≤ n) (hk : (k:ℝ)+1 ≤ 4)
    (hv : 0 ≤ v) (hv' : v ≤ f₂ ((k:ℝ)+1))
    (hz : 0 ≤ z) (ht : z ≤ t) (ht' : t ≤ 0.7) :
    20/21*M*v*damp z ((k:ℝ)+1) ≤
      2*(upto M t ((k+1)*n)-upto M t (k*n)) := by
  let c := (k:ℝ)+1
  have hc : 0 < c := by unfold c; positivity
  have hu : 0 ≤ damp z c := by
    have hh : c*z ≤ 4*0.7 := mul_le_mul hk (ht.trans ht') hz (by norm_num)
    have he := pow_le_pow_left₀ (mul_nonneg hc.le hz) hh 2
    rw [mul_pow] at he
    exact div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by positivity)
  have h₁ : (n:ℝ)*(v*damp z c) ≤
      ∑ j ∈ range n, 2*ell t (grid M (k*n+j)) := by
    rw [show (n:ℝ)*(v*damp z c) = ∑ _j ∈ range n, v*damp z c by simp [nsmul_eq_mul]]
    refine sum_le_sum fun j hj => ?_
    have hx := grid_pos hM (k*n+j)
    have he : grid M (k*n+j) ≤ c := by
      rw [grid,div_le_iff₀ hM]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hn hc.le)
      unfold c
      exact_mod_cast (show k*n+j+1 ≤ (k+1)*n by rw [Nat.add_mul,one_mul]; rw [mem_range] at hj; omega)
    have hπ : grid M (k*n+j)*t ≤ π := by
      have hi := mul_le_mul (he.trans hk) ht' (hz.trans ht) (by norm_num)
      linarith [Real.pi_gt_three]
    exact (mul_le_mul (hv'.trans (f₂_dec hx he)) (damp_dec hx he z) hu
      (f₂_pos hx).le).trans (one_damp hx hz ht hπ)
  rw [upto,upto,Nat.add_mul,one_mul,sum_range_add,add_sub_cancel_left,Finset.mul_sum, mul_assoc]
  exact (mul_le_mul_of_nonneg_right h₀ (mul_nonneg hv hu)).trans h₁

theorem Scale.denom_four (r : Scale m a b u M) (hu : 6.5 ≤ u)
    (hz : 0 ≤ z) (ht : z ≤ t) (ht' : t ≤ 0.7) :
    M*z^2*(2.32-1.05*z^2)/(1+z^2) ≤
      2*(∑ j ∈ range m, ell t (grid M j)) := by
  let n := ⌊M⌋₊
  have hp := r.Mp
  have hn : (n:ℝ) ≤ M := Nat.floor_le hp.le
  have h₀ : 20/21*M ≤ n := by linarith [Nat.lt_floor_add_one M,r.wide]
  have hnm : 4*n ≤ m := by
    have h₁ : (4:ℝ)*n ≤ m := by rw [r.eq]; nlinarith
    exact_mod_cast h₁
  have h₁ := rectangle (k:=0) hp hn h₀ (by norm_num) (v:=0.92) (by norm_num)
    (by simpa using factor_one) hz ht ht'
  have h₂ := rectangle (k:=1) hp hn h₀ (by norm_num) (v:=0.72) (by norm_num)
    (by convert factor_two using 2; norm_num) hz ht ht'
  have h₃ := rectangle (k:=2) hp hn h₀ (by norm_num) (v:=0.495) (by norm_num)
    (by convert factor_three using 2; norm_num) hz ht ht'
  have h₄ := rectangle (k:=3) hp hn h₀ (by norm_num) (v:=0.304) (by norm_num)
    (by convert factor_four using 2; norm_num) hz ht ht'
  have hh : upto M t (4*n) ≤ ∑ j ∈ range m, ell t (grid M j) :=
    sum_le_sum_of_subset_of_nonneg (range_mono hnm) (fun j _ _ => ell_nn _ _)
  have zero : upto M t (0*n) = 0 := by simp [upto]
  have hl := add_le_add (add_le_add h₁ h₂) (add_le_add h₃ h₄)
  norm_num only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,zero_add,show (1:ℝ)+1=2 by norm_num,
    show (2:ℝ)+1=3 by norm_num,show (3:ℝ)+1=4 by norm_num,damp] at hl
  have hg : 0 ≤ M*z^2 := by positivity
  have hk : 0 ≤ M*z^4 := by positivity
  field_simp at hl ⊢
  linarith only [hl,hg,hk,mul_le_mul_of_nonneg_right hh (show 0 ≤ 1+z^2 by positivity),
    congrArg (fun t => t*(1+z^2)) zero]

end Narayana.Wing
