module

public import Narayana.SmallLoss

@[expose] public section

noncomputable section
namespace Narayana.Wing
open Finset Real MeasureTheory Arc
open scoped Topology

/-! On the first grid the numerator argument exceeds its paired denominator
argument by at least u. Retaining the resulting decrease of squared sinc
adds a uniform amount to the lower bound for the logarithmic loss. -/

variable {x y z t l c : ℝ}

theorem chord_drops (hx : 0 < x) (hl : 0 ≤ l) (hy : l+x ≤ y)
    (hz : 0 ≤ z) (ht : z ≤ t) (hπ : x*t ≤ π) (hL : l^2*z^2 ≤ 36) :
    (1+l^2*z^2/12)*chord y t ≤ chord x t := by
  have hxy : x ≤ y := by linarith
  have hy0 := hx.trans_le hxy
  rcases (hz.trans ht).eq_or_lt with hh|ht'
  · rw [← hh]; simp [chord]
  have hsin : 0 ≤ sin (x*t/2) := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
    (by linarith [Real.pi_pos])
  have h : ∃ d : ℝ, 0 ≤ d ∧ (1+l^2*z^2/12)*d^2 ≤ 1 ∧
      |sin (y*t/2)| * x ≤ sin (x*t/2)*y*d := by
    rcases le_total (y*t/2) π with hh|hh
    · let w := ((y*t/2)^2-(x*t/2)^2)/6
      refine ⟨Real.exp (-w),(Real.exp_pos _).le,?_,?_⟩
      · rw [Real.exp_neg,inv_pow,← Real.exp_natCast_mul,← div_eq_mul_inv,
          div_le_iff₀ (Real.exp_pos _),one_mul]
        refine le_trans ?_ (Real.add_one_le_exp _)
        have he : l^2 ≤ y^2-x^2 := by
          linarith [pow_le_pow_left₀ (by positivity) hy 2,mul_nonneg hl hx.le]
        have h₁ := mul_le_mul_of_nonneg_right he (sq_nonneg t)
        have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz ht 2) (sq_nonneg l)
        unfold w
        push_cast
        linarith
      rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) hh)]
      apply le_of_mul_le_mul_left _ ht'
      unfold w
      rw [← neg_div]
      linarith [sin_decay (by positivity : 0 < x*t/2) (by gcongr : x*t/2 ≤ y*t/2) hh]
    refine ⟨1/2,by norm_num,by linarith,?_⟩
    have h₁ := Real.mul_le_sin (show 0 ≤ x*t/2 by positivity) (by linarith)
    have h₂ : x*t ≤ π*sin (x*t/2) := by
      have hh := mul_le_mul_of_nonneg_left h₁ Real.pi_pos.le
      have := Real.pi_pos
      field_simp at hh
      linarith
    apply le_of_mul_le_mul_left _ ht'
    linarith [mul_le_mul_of_nonneg_right hh hsin,
      mul_le_mul_of_nonneg_right (Real.abs_sin_le_one (y*t/2)) (show 0 ≤ x*t by positivity)]
  obtain ⟨d,hd,hb,ha⟩ := h
  have hp : chord y t ≤ chord x t*d^2 := by
    rw [chord_eq hx,chord_eq hy0,← sq_abs (2*sin (y*t/2)/y),abs_div,abs_mul,abs_of_pos hy0,
      abs_of_pos (by norm_num : (0:ℝ)<2),← mul_pow,div_mul_eq_mul_div]
    exact pow_le_pow_left₀ (by positivity) ((div_le_div_iff₀ hy0 hx).mpr (by linarith)) 2
  refine le_trans (mul_le_mul_of_nonneg_left hp (by positivity)) ?_
  linarith [mul_le_mul_of_nonneg_left hb (chord_nn x t)]

theorem pair_drop {a : ℝ} (hx : 0 < x) (hy : x ≤ y) (hz : 0 ≤ z)
    (ht : z ≤ t) (hπ : x*t ≤ π) (hc : x ≤ c) (hv : 0 ≤ 1-c^2*z^2/24)
    (ha : 0 ≤ a) (he : (1+a)*chord y t ≤ chord x t) :
    (f₂ x-f₂ y+a*f₂ x)*edge z c ≤ (1+a)*(2*(ell t x-ell t y)) := by
  have hh : 0 ≤ f₂ x-f₂ y+a*f₂ x := add_nonneg (sub_nonneg.mpr (f₂_dec hx hy))
    (mul_nonneg ha (f₂_pos hx).le)
  refine le_trans (mul_le_mul_of_nonneg_left
    ((edge_le hx hc hz hv).trans (sat_le (chord_nn _ _) (chord_inc hx hz ht hπ))) hh) ?_
  rw [mul_sub (2:ℝ),ell_eq hx,ell_eq (hx.trans_le hy)]
  apply le_trans _ (mul_le_mul_of_nonneg_left (loss_log (height_nn x t) (height_nn y t))
    (by positivity : 0 ≤ 1+a))
  have h₁ := mul_le_mul_of_nonneg_left he (f₂_pos (hx.trans_le hy)).le
  have h₂ := mul_nonneg hh (chord_nn x t)
  have h₃ := height_nn x t
  have h₄ := mul_nonneg (add_nonneg zero_le_one ha)
    (sub_nonneg.mpr (show height t y ≤ height t x from
      mul_le_mul (f₂_dec hx hy) (chord_dec hx hy (hz.trans ht) hπ) (chord_nn _ _) (f₂_pos hx).le))
  rw [sat,← mul_div_assoc,← mul_div_assoc]
  apply div_le_div₀ h₄ _ (show 0 < 1 + height t x by linarith only [h₃]) (add_le_add_right
    (mul_le_of_le_one_left (chord_nn _ _) (f₂_le hx)) _)
  unfold height
  linarith

variable {m a b : ℕ} {u M : ℝ}

/-- Sum the strengthened bound over the first grid and retain the ordinary bound on the second. -/
theorem Close.drop (h : Close m a b u M) (hl : 0 ≤ l) (hl' : l ≤ u) (hc : u ≤ c) (hc₂ : c ≤ 2)
    (hz : 0 ≤ z) (hv : 0 ≤ 1-c^2*z^2/24) (hL : l^2*z^2 ≤ 36)
    (ht : z ≤ t) (ht' : t ≤ π/u) :
    (bracket m a b u f₂ + (l^2*z^2/12)*108*(1-c^2/12))*edge z c ≤
      (1+l^2*z^2/12)*(2*fall m a b u t) := by
  have hu := h.toScale.up
  have hr := h.toScale
  have hb : ∀ i ∈ keys m b, xx m u i*t ≤ π := by
    intro i hi
    linarith [mul_le_mul_of_nonneg_right (hr.toBase.xle hu hi) (hz.trans ht),(le_div_iff₀ hu).mp ht']
  have hp : 0 ≤ edge z c := by unfold edge sat; positivity
  have ha : 0 ≤ l^2*z^2/12 := by positivity
  have hc' : 0 ≤ c := hu.le.trans hc
  have hk : ∑ _j ∈ range m, (l^2*z^2/12)*(1-c^2/12) ≥ (l^2*z^2/12)*108*(1-c^2/12) := by
    rw [sum_const,card_range,nsmul_eq_mul]
    have hh : 0 ≤ 1-c^2/12 := by linarith [pow_le_pow_left₀ hc' hc₂ 2]
    linarith [mul_le_mul_of_nonneg_right hr.toBase.mbig (mul_nonneg ha hh)]
  rw [fall,bracket,bracket,keys,sum_disjSum,sum_disjSum]
  have h₁ : ((∑ j ∈ range m, (f₂ (xx m u (.inl j))-f₂ (yy m a b u (.inl j))))+
        (l^2*z^2/12)*108*(1-c^2/12))*edge z c ≤
      (1+l^2*z^2/12)*(2*∑ j ∈ range m, (ell t (xx m u (.inl j))-ell t (yy m a b u (.inl j)))) := by
    refine le_trans (mul_le_mul_of_nonneg_right (add_le_add_right hk _) hp) ?_
    rw [← sum_add_distrib,sum_mul,mul_sum,mul_sum]
    refine sum_le_sum fun j hj => ?_
    have hi : Sum.inl j ∈ keys m b := by simpa [keys] using hj
    have hx := hr.toBase.xpos hu hi
    have hx' := (hr.toBase.xle hu hi).trans hc
    have hy := hr.toBase.xy hu hi
    have hγ : l+xx m u (.inl j) ≤ yy m a b u (.inl j) := by
      rw [hr.grid₁]; exact (add_le_add_left hl' _).trans (hr.gridY j)
    have he := chord_drops hx hl hγ hz ht (hb _ hi) hL
    have hf : 1-c^2/12 ≤ f₂ (xx m u (.inl j)) := by
      have hx'' := defect_upper hx
      unfold defect at hx''
      linarith [pow_le_pow_left₀ hx.le hx' 2]
    refine le_trans ?_ (pair_drop hx hy hz ht (hb _ hi) hx' hv ha he)
    exact mul_le_mul_of_nonneg_right (add_le_add_right (mul_le_mul_of_nonneg_left hf ha) _) hp
  have h₂ : (∑ j ∈ range b, (f₂ (xx m u (.inr j))-f₂ (yy m a b u (.inr j))))*edge z c ≤
      (1+l^2*z^2/12)*(2*∑ j ∈ range b, (ell t (xx m u (.inr j))-ell t (yy m a b u (.inr j)))) := by
    refine le_trans ?_ (le_mul_of_one_le_left (mul_nonneg (by norm_num) (hr.second t))
      (le_add_of_nonneg_right ha))
    rw [sum_mul,mul_sum]
    refine sum_le_sum fun j hj => ?_
    have hi : Sum.inr j ∈ keys m b := by simpa [keys] using hj
    exact pair_edge (hr.toBase.xpos hu hi) (hr.toBase.xy hu hi) hz ht (hb _ hi)
      ((hr.toBase.xle hu hi).trans hc) hv
  linarith only [h₁,h₂]

end Narayana.Wing
