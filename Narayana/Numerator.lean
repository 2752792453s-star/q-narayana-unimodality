module

public import Narayana.WallUpper
public import Narayana.Second
public import Narayana.OscSum

@[expose] public section

noncomputable section
namespace Narayana.Arc
open Finset Real MeasureTheory
open scoped Topology

/-! The numerator estimate of the long arc, as a finite sum. -/

theorem wall_sum {m : ℕ} (hm : 0 < m) :
    (∑ j ∈ range m, wall (1+stepX m j)) ≤ 0.48*m := by
  have hn : 0 < (m:ℝ) := by positivity
  have e₁ : Real.exp (-1) ≤ 0.368 := by linarith [Real.exp_neg_one_lt_d9]
  have e₂ : 0.135 ≤ Real.exp (-2*1) := by apply exp_lo 2 <;> norm_num [taylor]
  have e₃ : Real.exp (-3) ≤ 0.050 := by apply exp_hi 3 <;> norm_num [taylor]
  have e₅ : Real.exp (-5) ≤ 0.007 := by apply exp_hi 5 <;> norm_num [taylor]
  have h₁ := exp_sum_le hm (by norm_num : (0:ℝ) < 1)
  have h₃ := exp_sum_le hm (by norm_num : (0:ℝ) < 3)
  have h₅ := exp_sum_le hm (by norm_num : (0:ℝ) < 5)
  refine le_trans (sum_le_sum (s:=range m) (fun j hj =>
    wall_exp (show 1 ≤ 1+stepX m j from le_add_of_nonneg_right
      (stepX_range (mem_range.mp hj)).1.le))) ?_
  simp only [sum_add_distrib,← Finset.mul_sum]
  have h₁' := h₁.trans (mul_le_mul_of_nonneg_right (show
    (Real.exp (-1)-Real.exp (-2*1))/1 ≤ 0.233 by linarith) hn.le)
  have h₃' := h₃.trans (mul_le_mul_of_nonneg_right (show
    (Real.exp (-3)-Real.exp (-2*3))/3 ≤ 0.017 by
      exact div_le_iff₀ (by norm_num) |>.mpr ((sub_le_self _ (Real.exp_pos _).le).trans (e₃.trans (by norm_num)))) hn.le)
  have h₅' := h₅.trans (mul_le_mul_of_nonneg_right (show
    (Real.exp (-5)-Real.exp (-2*5))/5 ≤ 0.0014 by
      exact div_le_iff₀ (by norm_num) |>.mpr ((sub_le_self _ (Real.exp_pos _).le).trans (e₅.trans (by norm_num)))) hn.le)
  linarith only [h₁',h₃',h₅',hn]

def saving (m a j : ℕ) := ((a:ℝ)/m)*(2-stepX m j-((a:ℝ)/m)/2)/4

theorem saving_sum {m a b : ℕ} (ha : a < m) (hb : b ≤ a) :
    (a:ℝ)/m*((b:ℝ)/m)*m/4 ≤ ∑ j ∈ range b, saving m a j := by
  have hn : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hh : (a:ℝ)+b+1 ≤ 2*m := by exact_mod_cast (show a+b+1 ≤ 2*m by omega)
  simp only [saving,stepX,← Finset.sum_div,← Finset.mul_sum,sum_sub_distrib,
    sum_const,card_range,nsmul_eq_mul,grid_sum]
  field_simp
  linarith [mul_le_mul_of_nonneg_left hh (show 0 ≤ (a:ℝ)*b by positivity)]

theorem numerator_wall {m a b : ℕ} (ha : a < m) (hb : b ≤ a) :
    (∑ j ∈ range m, wall (stepY m a b j)) ≤
      0.48*m - (a:ℝ)/m*((b:ℝ)/m)*m/4 := by
  have hm : 0 < m := by omega
  have he : (∑ j ∈ range m, wall (stepY m a b j)) ≤
      ∑ j ∈ range m, (wall (1+stepX m j) - (if j < b then saving m a j else 0)) := by
    refine sum_le_sum fun j hj => ?_
    have hx := (stepX_range (mem_range.mp hj)).1
    rw [stepY_eq hm]
    split
    · exact wall_step hx.le (by positivity)
    · simp
  have hf : (range m).filter (fun j => j < b) = range b := by
    ext j; simp only [mem_filter,mem_range]; omega
  rw [sum_sub_distrib,← sum_filter,hf] at he
  exact he.trans (sub_le_sub (wall_sum hm) (saving_sum ha hb))

theorem osc_wall_gain {x : ℝ} (hx : 0 < x) (hx' : x ≤ 3) (t : ℝ) :
    osc 1 t x + 0.045*(1+cos (t*x)) ≤ wall x := by
  have hs := Real.sinh_pos_iff.mpr (by positivity : 0 < x/2)
  have hc := Real.cosh_pos (x/2)
  have h₀ : cosh (x/2) ≤ 2.355 := by
    have h₁ : Real.exp 1.5 ≤ 4.482 := by apply exp_hi 2 <;> norm_num [taylor]
    have h₂ : Real.exp (-1.5) ≤ 0.224 := by apply exp_hi 2 <;> norm_num [taylor]
    have h₃ : cosh (x/2) ≤ cosh 1.5 := by
      apply increasing (f:=fun z => cosh z) (by linarith)
      exact fun z hz => ⟨_,Real.hasDerivAt_cosh z,Real.sinh_nonneg_iff.mpr (by linarith [hz.1])⟩
    refine h₃.trans ?_
    rw [Real.cosh_eq]
    linarith
  have ha := Real.log_le_sub_one_of_pos
    (by positivity : 0 < (1+ratio 1 t x^2)/(1+1/sinh (x/2)^2))
  rw [Real.log_div (by positivity) (by positivity),wall_sq hx] at ha
  have hb : (1+ratio 1 t x^2)/(1+1/sinh (x/2)^2)-1 =
      -((1+cos (t*x))/(2*cosh (x/2)^2)) := by
    have he : cos (t*x) = 1-2*sin (t*x/2)^2 := by
      rw [Real.sin_sq,show cos (t*x) = 2*cos (t*x/2)^2-1 by
        rw [← Real.cos_two_mul,show 2*(t*x/2)=t*x by ring]]
      ring
    rw [he,ratio,one_mul,div_pow,sq_abs,Real.cosh_sq]
    field_simp
    ring
  rw [hb] at ha
  have hh : 0.09*(1+cos (t*x)) ≤ (1+cos (t*x))/(2*cosh (x/2)^2) := by
    rw [le_div_iff₀ (by positivity)]
    have hc' : 0.18*cosh (x/2)^2 ≤ 1 := by linarith [pow_le_pow_left₀ hc.le h₀ 2]
    linarith [mul_le_mul_of_nonneg_left hc' (show 0 ≤ 1+cos (t*x) by linarith [Real.neg_one_le_cos (t*x)])]
  unfold osc
  linarith


theorem numerator {m a b : ℕ} (ha : a < m) (hb : b ≤ a) (t : ℝ) :
    (∑ j ∈ range m, osc 1 t (stepY m a b j)) ≤
      0.48*m - (a:ℝ)/m*((b:ℝ)/m)*m/4 := by
  have hm : 0 < m := by omega
  refine le_trans (sum_le_sum fun j hj => ?_) (numerator_wall ha hb)
  exact osc_wall (by linarith [stepY_ge hm a b j,(stepX_range (mem_range.mp hj)).1]) t

variable {m a b k : ℕ} {t r θ : ℝ} (h : Sector m t r θ k)
include h

theorem Sector.cos_low {i n : ℕ} (hin : i ≤ n) (z : ℝ) :
    -((m:ℝ)/r) ≤ ∑ j ∈ Ico i n, cos (((j:ℝ)+1)*θ+z) := by
  let g := fun j : ℕ => sin (((j:ℝ)+1/2)*θ+z)
  have hs := lt_of_lt_of_le (div_pos h.rp h.mp) h.sine_lower
  have he : 2*sin (θ/2)*(∑ j ∈ Ico i n, cos (((j:ℝ)+1)*θ+z)) = g n - g i := by
    rw [Finset.mul_sum,← sum_Ico_sub _ hin]
    refine sum_congr rfl fun j _ => ?_
    simp only [g,Nat.cast_add,Nat.cast_one]
    rw [show ((j:ℝ)+1+1/2)*θ+z=((j:ℝ)+1)*θ+z+θ/2 by ring,
      show ((j:ℝ)+1/2)*θ+z=((j:ℝ)+1)*θ+z-θ/2 by ring,
      Real.sin_add (_+z),Real.sin_sub (_+z)]
    ring
  have hh := mul_le_mul_of_nonneg_right h.sine_lower (div_pos h.mp h.rp).le
  rw [div_mul_div_cancel₀ h.mp.ne',div_self h.rp.ne'] at hh
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*sin (θ/2))
  rw [he]
  have hn : -1 ≤ g n := Real.neg_one_le_sin _
  have hi : g i ≤ 1 := Real.sin_le_one _
  linarith

theorem Sector.yLattice (hm : 0 < m) (hb : b ≤ m) (a : ℕ) :
    -2*((m:ℝ)/r) ≤ ∑ j ∈ range m, cos (t*stepY m a b j) := by
  rw [← sum_range_add_sum_Ico _ hb]
  have h₁ := h.cos_low (Nat.zero_le b) (t*(1+(a:ℝ)/m))
  rw [Nat.Ico_zero_eq_range] at h₁
  rw [show -2*((m:ℝ)/r) = -((m:ℝ)/r) + -((m:ℝ)/r) by ring]
  refine add_le_add (h₁.trans_eq ?_) ((h.cos_low hb t).trans_eq ?_)
  · refine sum_congr rfl fun j hj => ?_
    rw [stepY_eq hm,ite_eq_left (mem_range.mp hj),stepX,h.angle]
    push_cast
    congr 1
    ring
  · refine sum_congr rfl fun j hj => ?_
    rw [stepY_eq hm,ite_eq_right (not_lt.mpr (mem_Ico.mp hj).1),stepX,h.angle]
    push_cast
    congr 1
    ring

theorem Sector.numerator_far (ha : a < m) (hb : b ≤ a) (hr : 8 ≤ r) :
    (∑ j ∈ range m, osc 1 t (stepY m a b j)) ≤
      0.447*m - (a:ℝ)/m*((b:ℝ)/m)*m/4 := by
  have hm : 0 < m := by omega
  have ah : (a:ℝ)/m ≤ 1 := (div_le_one h.mp).mpr (by exact_mod_cast ha.le)
  have hh : ∑ j ∈ range m, (osc 1 t (stepY m a b j)+0.045*(1+cos (t*stepY m a b j))) ≤
      0.48*m - (a:ℝ)/m*((b:ℝ)/m)*m/4 := by
    refine le_trans (sum_le_sum fun j hj => ?_) (numerator_wall ha hb)
    have hx := stepX_range (mem_range.mp hj)
    have hy : 0 < stepY m a b j := by linarith [hx.1,stepY_ge hm a b j]
    refine osc_wall_gain hy ?_ t
    rw [stepY_eq hm]
    split <;> linarith [hx.2]
  rw [sum_add_distrib,← Finset.mul_sum,sum_add_distrib,sum_const,card_range,
    nsmul_eq_mul,mul_one] at hh
  have hc : (m:ℝ)/r ≤ (m:ℝ)/8 := div_le_div_of_nonneg_left h.mp.le (by norm_num) hr
  linarith [h.yLattice hm (hb.trans ha.le) a,h.mp]

end Narayana.Arc
