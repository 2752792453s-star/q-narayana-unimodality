module

public import Narayana.Barrier

@[expose] public section

noncomputable section
namespace Narayana.Arc
open Finset Real MeasureTheory
open scoped Topology

/-! A polynomial majorant of log((1+z)/(1-z)) on [0, exp(-1)].
This permits an elementary finite geometric estimate. -/

def arch (z : ℝ) := 2*z+(2/3)*z^3+0.47*z^5

theorem wall_log {x : ℝ} (hx : 0 < x) :
    wall x = Real.log (1+Real.exp (-x)) - Real.log (1-Real.exp (-x)) := by
  have hp : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hs := Real.sinh_pos_iff.mpr (by positivity : 0 < x/2)
  rw [wall,← Real.log_div (by positivity) (by linarith)]
  congr 1
  rw [div_eq_div_iff hs.ne' (by linarith)]
  have hh : Real.exp (-x)*(sinh (x/2)+cosh (x/2)) = cosh (x/2)-sinh (x/2) := by
    rw [Real.sinh_add_cosh,Real.cosh_sub_sinh,← Real.exp_add,show -x+x/2= -(x/2) by ring]
  linarith

theorem arch_deriv {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 0.368) :
    1/(1+z) + 1/(1-z) ≤ 2+2*z^2+2.35*z^4 := by
  have hp : 0 < 1-z := by linarith
  have h₁ : z^2 ≤ 0.368^2 := pow_le_pow_left₀ hz hz' 2
  have h₂ : 0 ≤ z^4*(0.35-2.35*z^2) :=
    mul_nonneg (by positivity) (by linarith)
  field_simp
  linarith

theorem arch_bound {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 0.368) :
    Real.log (1+z) - Real.log (1-z) ≤ arch z := by
  let f := fun t => arch t - (Real.log (1+t)-Real.log (1-t))
  have he : f 0 ≤ f z := by
    apply increasing hz
    intro t ht
    have hl := ht.1
    have hh := ht.2.trans hz'
    have hd := hasDerivAt_id' t
    have ha := ((hd.const_mul 2).fun_add ((hd.fun_pow 3).const_mul (2/3))).fun_add
      ((hd.fun_pow 5).const_mul 0.47)
    have hb := ((hd.const_add 1).log (by linarith)).fun_sub
      ((hd.const_sub 1).log (by linarith))
    refine ⟨_,ha.fun_sub hb,?_⟩
    have h := arch_deriv hl hh
    norm_num [neg_div] at h ⊢
    linarith
  simpa [f,arch,sub_nonneg] using he

theorem wall_exp {x : ℝ} (hx : 1 ≤ x) :
    wall x ≤ 2*Real.exp (-1*x)+(2/3)*Real.exp (-3*x)+0.47*Real.exp (-5*x) := by
  have h₁ := (Real.exp_le_exp.mpr (neg_le_neg hx)).trans
    (le_trans Real.exp_neg_one_lt_d9.le (by norm_num : (0.3678794412:ℝ) ≤ 0.368))
  rw [wall_log (by linarith)]
  refine (arch_bound (Real.exp_pos _).le h₁).trans_eq ?_
  rw [arch,← Real.exp_natCast_mul,← Real.exp_natCast_mul]
  push_cast
  ring_nf

theorem exp_sum_le {m : ℕ} (hm : 0 < m) {c : ℝ} (hc : 0 < c) :
    (∑ j ∈ range m, Real.exp (-c*(1+stepX m j))) ≤
      (Real.exp (-c)-Real.exp (-2*c))/c*m := by
  have hn : 0 < (m:ℝ) := by positivity
  let f := fun j : ℕ => Real.exp (-c*(1+(j:ℝ)/m))
  have e (j : ℕ) : f j = Real.exp (c/m)*f (j+1) := by
    unfold f
    rw [← Real.exp_add]
    push_cast
    congr 1
    ring
  have h : (c/m)*(∑ j ∈ range m, f (j+1)) ≤ ∑ j ∈ range m, (f j-f (j+1)) := by
    rw [Finset.mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [e j]
    linarith [mul_le_mul_of_nonneg_right (Real.add_one_le_exp (c/m))
      (show 0 ≤ f (j+1) from (Real.exp_pos _).le)]
  rw [sum_range_sub',show f 0 = Real.exp (-c) by simp [f],
    show f m = Real.exp (-2*c) by unfold f; rw [div_self hn.ne']; congr 1; ring,
    div_mul_eq_mul_div,div_le_iff₀ hn,mul_comm c] at h
  rw [div_mul_eq_mul_div,le_div_iff₀ hc]
  exact h

end Narayana.Arc
