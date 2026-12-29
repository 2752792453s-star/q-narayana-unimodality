module

public import Narayana.Radial

@[expose] public section

noncomputable section
namespace Narayana.Wing
open Finset Real MeasureTheory Arc
open scoped Topology

/-! The far saddle has at least 21 lattice steps per unit.
At the other end it joins the analytic proof already used in the middle. -/
variable {m a b k : ℕ} {u M : ℝ}

theorem exp_grid {c : ℝ} (hc : 0 < c) (hM : 0 < M) (n : ℕ) :
    (∑ j ∈ range n, Real.exp (-c*grid M j)) ≤ M/c := by
  let f := fun i : ℕ => Real.exp (-c*((i:ℝ)/M))
  have he (i : ℕ) : Real.exp (c/M)*f (i+1) = f i := by
    unfold f
    rw [← Real.exp_add]
    push_cast
    congr 1
    ring
  have h : (c/M)*(∑ j ∈ range n, f (j+1)) ≤ ∑ j ∈ range n, (f j - f (j+1)) := by
    rw [Finset.mul_sum]
    refine sum_le_sum fun j _ => ?_
    linarith [mul_le_mul_of_nonneg_right (Real.add_one_le_exp (c/M))
      (show 0 ≤ f (j+1) from (Real.exp_pos _).le),he j]
  rw [sum_range_sub',show f 0 = 1 by simp [f],div_mul_eq_mul_div,div_le_iff₀ hM] at h
  change (∑ j ∈ range n, f (j+1)) ≤ M/c
  rw [le_div_iff₀ hc]
  linarith [mul_pos (show 0 < f n from Real.exp_pos _) hM]

theorem coth_res {x : ℝ} (hx : 0 < x) :
    x/2 ≤ cothTerm x ∧ cothTerm x ≤ x/2 + Real.exp (-(1/2)*x) := by
  have hs := Real.sinh_pos_iff.mpr (by positivity : 0 < x/2)
  have hr := Real.self_le_sinh_iff.mpr (by positivity : 0 ≤ x/2)
  rw [cothTerm,le_div_iff₀ hs,div_le_iff₀ hs,show -(1/2)*x= -(x/2) by ring,← Real.cosh_sub_sinh]
  have hh : 0 < cosh (x/2) - sinh (x/2) := by rw [Real.cosh_sub_sinh]; positivity
  constructor <;> nlinarith [mul_nonneg hx.le hh.le,mul_nonneg (sub_nonneg.mpr hr) hh.le]

theorem Base.degree_sum (h : Base m a b) (u : ℝ) :
    (∑ i ∈ keys m b, (yy m a b u i / 2 - xx m u i / 2)) = D m a b * u/(2*m) := by
  have hn := h.mn
  have he (j : ℕ) : yy m a b u (.inl j)/2 - xx m u (.inl j)/2 =
      u/2 + (if j < b then a*u/(2*m) else 0) := by
    change u*stepY m a b j/2-u*stepX m j/2 = _
    rw [stepY_eq h.mp]
    split <;> ring
  have hf (j : ℕ) : yy m a b u (.inr j)/2 - xx m u (.inr j)/2 = a*u/(2*m) := by
    simp only [yy,xx,leftEnd,rightEnd,Nat.cast_add]
    ring
  have hfilter : (range m).filter (fun j => j < b) = range b := by
    ext j; simp only [mem_filter,mem_range]; have := h.bm; omega
  rw [keys,sum_disjSum]
  simp only [he,hf,sum_add_distrib,← sum_filter,hfilter,sum_const,card_range,nsmul_eq_mul,D]
  push_cast
  field_simp
  ring

theorem Scale.radial_low (r : Scale m a b u M) :
    D m a b * u/(2*m) - 4*M ≤ radial m a b u := by
  have h := r.toBase
  have h₁ (i : ℕ ⊕ ℕ) (hi : i ∈ keys m b) :
      yy m a b u i / 2 - xx m u i / 2 - Real.exp (-(1/2)*xx m u i) ≤
        -(cothTerm (xx m u i) - cothTerm (yy m a b u i)) := by
    linarith [(coth_res (h.ypos r.up hi)).1,(coth_res (h.xpos r.up hi)).2]
  rw [← h.degree_sum,radial,bracket,← Finset.sum_neg_distrib]
  refine le_trans ?_ (sum_le_sum h₁)
  rw [sum_sub_distrib (f:=fun i => yy m a b u i / 2 - xx m u i / 2)]
  apply sub_le_sub_left
  rw [keys,sum_disjSum]
  simp only [r.grid₁,r.grid₂]
  linarith [exp_grid (c:=1/2) (by norm_num) r.Mp m,exp_grid (c:=1/2) (by norm_num) r.Mp b]

theorem Base.find_radius (h : Base m a b) (hk : 1765 ≤ k)
    (he : tilt (pool m a b) 0.86 ≤ offset m (D m a b) k) :
    ∃ u M, Scale m a b u M ∧ radial m a b u = u*offset m (D m a b) k := by
  let f := fun x => radial m a b x - x*offset m (D m a b) k
  have hn := h.mn
  have hh := h.mbig
  have hc : ContinuousOn f (Set.Icc 0.86 ((m:ℝ)/21)) :=
    (h.radial_cont.mono (fun x hx => show 0 < x by linarith [hx.1])).sub (by fun_prop)
  have h₁ : f 0.86 ≤ 0 := by
    unfold f
    rw [h.radial_eq (by norm_num : (0:ℝ) < 0.86)]
    linarith
  have h₂ : 0 ≤ f ((m:ℝ)/21) := by
    have hh' : Scale m a b (m/21) 21 := ⟨h,by linarith,le_rfl,by ring⟩
    unfold f offset
    have ht := hh'.radial_low
    have hs : (1765:ℝ) ≤ k := by exact_mod_cast hk
    field_simp at ht ⊢
    nlinarith [mul_le_mul_of_nonneg_left hs hn.le]
  obtain ⟨u,hu,h₃⟩ := intermediate_value_Icc (by linarith : (0.86:ℝ) ≤ (m:ℝ)/21) hc
    (show 0 ∈ Set.Icc _ _ from ⟨h₁,h₂⟩)
  have hp : 0 < u := by linarith [hu.1]
  exact ⟨u,m/u,⟨h,hu.1,(le_div_iff₀ hp).mpr (by linarith [hu.2]),by field_simp⟩,sub_eq_zero.mp h₃⟩

end Narayana.Wing
