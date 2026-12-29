module

public import Narayana.Remote
public import Narayana.Ratio

@[expose] public section

noncomputable section
namespace Narayana.Wing
open Finset Real MeasureTheory Arc
open scoped Topology

/-! At intermediate frequencies retain only lattice points with x ≤ c.
The sine has no zero on this initial interval. -/

variable {m a b : ℕ} {u M x c t z g r L d s v q : ℝ}

theorem head_one (hx : 0 < x) (hc : x ≤ c) (hz : 0 < z) (ht : z ≤ t)
    (hπ : t*c ≤ π) (hr : 0 ≤ r) (he : r*sinh (c/2) ≤ z*c/2-(z*c/2)^3/6)
    (hg : Real.exp (2*g) ≤ 1+r^2) :
    g ≤ ell t x := by
  have hp := hx.trans_le hc
  have ha : r*sinh (c*1/2) ≤ sin (z*c*1/2) := by
    rw [mul_one,mul_one]
    exact he.trans (sin_lower3 (by positivity))
  have hb := ratio_lower hp le_rfl (mul_pos hz hp) (mul_le_mul_of_nonneg_right ht hp.le)
    hπ (show 0 < x/c by positivity) ((div_le_one hp).mpr hc) le_rfl hr ha
  rw [ratio,mul_div_cancel₀ _ hp.ne',show t*c*(x/c)=t*x by field_simp] at hb
  rw [ell,osc,le_div_iff₀ (by norm_num),Real.le_log_iff_exp_le (by positivity),
    ratio,one_mul,mul_comm g]
  exact hg.trans (add_le_add_right (pow_le_pow_left₀ hr hb 2) _)

theorem sh_two : sinh (2/2) ≤ 1.176 := by
  have h : Real.exp (2/2) ≤ 2.719 := by apply exp_hi 1 <;> norm_num [taylor]
  have h' : 0.367 ≤ Real.exp (-(2/2)) := by apply exp_lo 1 <;> norm_num [taylor]
  rw [Real.sinh_eq]
  linarith

theorem sh_one : sinh (1/2) ≤ 0.522 := by
  have h : Real.exp (1/2) ≤ 1.649 := by apply exp_hi 1 <;> norm_num [taylor]
  have h' : 0.606 ≤ Real.exp (-(1/2)) := by apply exp_lo 1 <;> norm_num [taylor]
  rw [Real.sinh_eq]
  linarith

theorem sh_mid : sinh (1.5/2) ≤ 0.823 := by
  have h : Real.exp (1.5/2) ≤ 2.1171 := by apply exp_hi 1 <;> norm_num [taylor]
  have h' : 0.472 ≤ Real.exp (-(1.5/2)) := by apply exp_lo 1 <;> norm_num [taylor]
  rw [Real.sinh_eq]
  linarith

def Column (c z g : ℝ) : Prop :=
  ∀ {x t : ℝ}, 0 < x → x ≤ c → z ≤ t → t*c ≤ π → g ≤ ell t x

theorem column_cert (hz : 0 < z) (hr : 0 ≤ r) (hv : sinh (c/2) ≤ v)
    (he : r*v ≤ z*c/2-(z*c/2)^3/6) (hg : Real.exp (2*g) ≤ 1+r^2) : Column c z g :=
  fun hx hc ht hπ => head_one hx hc hz ht hπ hr
    ((mul_le_mul_of_nonneg_left hv hr).trans he) hg

/-- Count the head columns at 1 and c separately. Both rounding errors
enter with nonnegative coefficients, respectively g₁-g₂ and g₂. -/
theorem Scale.denom_head {g₁ g₂ : ℝ} (h : Scale m a b u M) (hc : 1 ≤ c) (hcu : c ≤ u)
    (hz : 0 < z) (ht : z ≤ t) (hπ : t*c ≤ π)
    (head : Column 1 z g₁) (tail : Column c z g₂) (hg : 0 ≤ g₂) (hg' : g₂ ≤ g₁) :
    (20/21*g₁+(c-1)*g₂)*M ≤ ∑ j ∈ range m, ell t (grid M j) := by
  have hp := h.Mp
  have hp' : 0 < c := by linarith
  let k := ⌊M⌋₊
  let n := ⌊c*M⌋₊
  have hkn : k ≤ n := Nat.floor_mono (le_mul_of_one_le_left hp.le hc)
  have hn : n ≤ m := Nat.floor_le_of_le (by rw [h.eq]; gcongr)
  have h₁ : (k:ℝ)*g₁ ≤ ∑ j ∈ range k, ell t (grid M j) := by
    rw [show (k:ℝ)*g₁ = ∑ _j ∈ range k, g₁ by simp [nsmul_eq_mul]]
    refine sum_le_sum fun j hj => ?_
    have hu : ((j+1:ℕ):ℝ) ≤ k := by exact_mod_cast mem_range.mp hj
    have hx : grid M j ≤ 1 := (div_le_one hp).mpr (hu.trans (Nat.floor_le hp.le))
    exact head (grid_pos hp j) hx ht ((mul_le_mul_of_nonneg_left hc (hz.le.trans ht)).trans hπ)
  have h₂ : ((n:ℝ)-k)*g₂ ≤ ∑ j ∈ Ico k n, ell t (grid M j) := by
    rw [show ((n:ℝ)-k)*g₂ = ∑ _j ∈ Ico k n, g₂ by
      rw [sum_const,nsmul_eq_mul,Nat.card_Ico,Nat.cast_sub hkn]]
    refine sum_le_sum fun j hj => ?_
    have hu : ((j+1:ℕ):ℝ) ≤ n := by exact_mod_cast (mem_Ico.mp hj).2
    have hx : grid M j ≤ c := (div_le_iff₀ hp).mpr (hu.trans (Nat.floor_le (by positivity)))
    exact tail (grid_pos hp j) hx ht hπ
  have h₃ := add_le_add h₁ h₂
  rw [Finset.sum_range_add_sum_Ico _ hkn] at h₃
  have hk : 20/21*M ≤ (k:ℝ) := by linarith [Nat.lt_floor_add_one M,h.wide]
  have hn' : (c-1/21)*M ≤ (n:ℝ) := by linarith [Nat.lt_floor_add_one (c*M),h.wide]
  refine le_trans ?_ (h₃.trans
    (sum_le_sum_of_subset_of_nonneg (range_mono hn) (fun j _ _ => ell_nn _ _)))
  linarith only [mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr hg'),
    mul_le_mul_of_nonneg_right hn' hg]

theorem Scale.head_loss {g₁ g₂ : ℝ} (h : Scale m a b u M) (hu : 2 ≤ u)
    (hc : 1 ≤ c) (hc' : c ≤ 2) (hz : 0 < z) (ht : z ≤ t) (hπ : t*c ≤ π)
    (head : Column 1 z g₁) (tail : Column c z g₂) (hg : 0 ≤ g₂) (hg' : g₂ ≤ g₁)
    (hq : q ≤ u) (hs : Real.exp (-q) ≤ s)
    (hd : d ≤ 20/21*g₁+(c-1)*g₂-2.02*s) : d*M ≤ fall m a b u t := by
  have hh := h.denom_head hc (hc'.trans hu) hz ht hπ head tail hg hg'
  have h₁ := (Real.exp_le_exp.mpr (neg_le_neg hq)).trans hs
  refine le_trans ?_ (h.raw t)
  linarith [h.large_numer hu t,mul_le_mul_of_nonneg_right hd h.Mp.le,
    mul_le_mul_of_nonneg_right h₁ h.Mp.le]

end Narayana.Wing
