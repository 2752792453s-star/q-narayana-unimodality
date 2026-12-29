module

public import Narayana.FirstBlock
public import Narayana.OuterRadius
public import Narayana.Exponential

@[expose] public section

noncomputable section
namespace Narayana.Wing
open Finset Real MeasureTheory Arc
open scoped Topology

/-! Exponential envelopes for the large-tilt regime. Each of the two grids
can be bounded separately, both for the original and for the shifted indices. -/

variable {m a b : ℕ} {u M x : ℝ}

private theorem wide_factor (hx : 4 ≤ x) :
    f₂ x ≤ 1.05*x^2*Real.exp (-x) ∧ f₃ x ≤ 0.56*x^3*Real.exp (-x) := by
  have hx' : 0 < x := by linarith
  have he : Real.exp (-x) ≤ 0.02 := by
    refine (Real.exp_le_exp.mpr (show -x ≤ -4 by linarith)).trans ?_
    apply exp_hi 4 <;> norm_num [taylor]
  have hp := Real.exp_pos (x/2)
  have hq : 0 < 1 - Real.exp (-x) := by linarith
  have hn : Real.exp (-(x/2)) = Real.exp (x/2)*Real.exp (-x) := by
    rw [← Real.exp_add]; congr 1; ring
  have hs : sinh (x/2) = Real.exp (x/2)*(1 - Real.exp (-x))/2 := by
    rw [Real.sinh_eq, hn]; ring
  have hc : cosh (x/2) = Real.exp (x/2)*(1 + Real.exp (-x))/2 := by
    rw [Real.cosh_eq, hn]; ring
  have hd : (Real.exp (x/2))^2 * Real.exp (-x) = 1 := by
    rw [sq, ← Real.exp_add, ← Real.exp_add, show x/2+x/2 + -x = 0 by ring, Real.exp_zero]
  have hf : f₂ x = x^2*Real.exp (-x)/(1 - Real.exp (-x))^2 := by
    rw [f₂, hs]
    field_simp
    linarith [congrArg (fun z => x^2*z) hd]
  have hf' : f₂ x ≤ 1.05*x^2*Real.exp (-x) := by
    rw [hf, div_le_iff₀ (by positivity)]
    have hg : 1 ≤ 1.05 * (1 - Real.exp (-x))^2 := by nlinarith [sq_nonneg (Real.exp (-x)-0.02)]
    linarith [mul_le_mul_of_nonneg_left hg (show 0 ≤ x^2*Real.exp (-x) by positivity)]
  have ht : cothTerm x ≤ 0.53*x := by
    rw [cothTerm, hs, hc]
    field_simp
    nlinarith
  refine ⟨hf', ?_⟩
  rw [f₃]
  apply (mul_le_mul ht hf' (f₂_pos hx').le (by positivity)).trans
  linarith [show 0 ≤ x^3*Real.exp (-x) by positivity]

private theorem wide_third (hx : 4 ≤ x) :
    f₃ x ≤ 0.9 * Real.exp ((4-x)/2) := by
  have hp : 0 ≤ x := by linarith
  have h₀ : x ≤ 6 * Real.exp ((x-6)/6) := by
    linarith [Real.add_one_le_exp ((x-6)/6)]
  have h₁ := pow_le_pow_left₀ hp h₀ 3
  rw [mul_pow, ← Real.exp_natCast_mul] at h₁
  have h₂ : Real.exp (-5) ≤ 0.007 := by
    apply exp_hi 5 <;> norm_num [taylor]
  calc
    _ ≤ 0.56*x^3*Real.exp (-x) := (wide_factor hx).2
    _ ≤ 0.56*(6^3*Real.exp ((3:ℕ)*((x-6)/6)))*Real.exp (-x) := by gcongr
    _ = 0.56*6^3*Real.exp (-5)*Real.exp ((4-x)/2) := by
      rw [mul_assoc (0.56*6^3), ← Real.exp_add, ← mul_assoc, mul_assoc (0.56*6^3),
        ← Real.exp_add]
      congr 2
      push_cast
      ring
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right h₂ (Real.exp_pos ((4-x)/2)).le,
        Real.exp_pos ((4-x)/2)]

private theorem wide_second (hx : 6.5 ≤ x) :
    f₂ x ≤ 0.068 * Real.exp (-0.68 * (x-6.5)) := by
  have hp : 0 ≤ x := by linarith
  have h₀ : x ≤ 6.5 * Real.exp (0.16*(x-6.5)) := by
    linarith [Real.add_one_le_exp (0.16*(x-6.5))]
  have h₁ := pow_le_pow_left₀ hp h₀ 2
  rw [mul_pow, ← Real.exp_natCast_mul] at h₁
  have h₂ : Real.exp (-6.5) ≤ 0.00153 := by
    apply exp_hi 7 <;> norm_num [taylor]
  calc
    _ ≤ 1.05*x^2*Real.exp (-x) := (wide_factor (show 4 ≤ x by linarith)).1
    _ ≤ 1.05*(6.5^2*Real.exp ((2:ℕ)*(0.16*(x-6.5))))*Real.exp (-x) := by gcongr
    _ = 1.05*6.5^2*Real.exp (-6.5)*Real.exp (-0.68*(x-6.5)) := by
      rw [mul_assoc (1.05*6.5^2), ← Real.exp_add, ← mul_assoc, mul_assoc (1.05*6.5^2),
        ← Real.exp_add]
      congr 2
      push_cast
      ring
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right h₂ (Real.exp_pos (-0.68*(x-6.5))).le,
        Real.exp_pos (-0.68*(x-6.5))]

private theorem wide_sum (hM : 21 ≤ M) (n : ℕ) (z : ℕ → ℝ)
    (hz : ∀ j ∈ range n, grid M j ≤ z j) : (∑ j ∈ range n, f₃ (z j)) ≤ 6*M := by
  have hp : 0 < M := by linarith
  let k := ⌈4*M⌉₊
  have hk : 4*M ≤ (k:ℝ) := Nat.le_ceil _
  have hk' : (k:ℝ) < 4*M+1 := Nat.ceil_lt_add_one (by positivity)
  have head (l : ℕ) (hl : l ≤ n) : (∑ j ∈ range l, f₃ (z j)) ≤ (l:ℝ) := by
    calc
      _ ≤ ∑ _j ∈ range l, (1:ℝ) := sum_le_sum fun j hj =>
        f₃_le ((grid_pos hp j).trans_le (hz j (range_mono hl hj)))
      _ = _ := by simp
  rcases le_total n k with hn | hn
  · have : (n:ℝ) ≤ k := by exact_mod_cast hn
    linarith [head n le_rfl]
  have tail : (∑ j ∈ range (n-k), f₃ (z (k+j))) ≤
      0.9*(∑ j ∈ range (n-k), Real.exp (-(1/2)*grid M j)) := by
    rw [mul_sum]
    refine sum_le_sum fun j hj => ?_
    have hi : k+j ∈ range n := by
      rw [mem_range] at hj ⊢
      omega
    have hh : 4 + grid M j ≤ z (k+j) := by
      apply le_trans _ (hz _ hi)
      unfold grid
      push_cast
      field_simp
      linarith
    apply (wide_third (show 4 ≤ z (k+j) by linarith [grid_pos hp j])).trans
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
  rw [← Nat.add_sub_of_le hn, sum_range_add]
  linarith [head k hn, exp_grid (c:=1/2) (by norm_num) hp (n-k)]

private theorem Scale.wide_key_sum (r : Scale m a b u M) (z : ℕ ⊕ ℕ → ℝ)
    (hz : ∀ i ∈ keys m b, xx m u i ≤ z i) :
    (∑ i ∈ keys m b, f₃ (z i)) ≤ 12*M := by
  have hl := wide_sum r.wide m (fun j => z (.inl j)) fun j hj => by
    rw [← r.grid₁]; exact hz _ (by simpa [keys] using hj)
  have hr := wide_sum r.wide b (fun j => z (.inr j)) fun j hj => by
    rw [← r.grid₂]; exact hz _ (by simpa [keys] using hj)
  rw [keys, sum_disjSum]
  linarith

theorem Scale.wide_control (r : Scale m a b u M) (hu : 6.5 ≤ u) :
    Control m a b u (12*M) := by
  refine r.toBase.control (by linarith) (by linarith [r.wide]) ?_ ?_
  · exact r.wide_key_sum _ (fun _ _ => le_rfl)
  · exact r.wide_key_sum _ (fun _ hi => r.toBase.xy r.up hi)

theorem Scale.wide_numer (r : Scale m a b u M) (hu : 6.5 ≤ u) (t : ℝ) :
    2*(∑ j ∈ range m, ell t (numer m a b u j)) ≤ 0.1*M*t^2 := by
  have hf : (∑ j ∈ range m, f₂ (numer m a b u j)) ≤
      0.068*(∑ j ∈ range m, Real.exp (-0.68*grid M j)) := by
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    have hn : u + grid M j ≤ numer m a b u j := r.gridY j
    apply (wide_second (show 6.5 ≤ numer m a b u j by linarith [grid_pos r.Mp j])).trans
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
  have he : (∑ j ∈ range m, f₂ (numer m a b u j)) ≤ 0.1*M := by
    have hv := exp_grid (c:=0.68) (by norm_num) r.Mp m
    apply hf.trans
    apply le_trans (mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 0.068))
    norm_num
    ring_nf
    exact le_rfl
  apply le_trans _ (mul_le_mul_of_nonneg_right he (sq_nonneg t))
  rw [mul_sum, sum_mul]
  exact sum_le_sum fun j _ => ell_upper (r.num_pos j) t

end Narayana.Wing
