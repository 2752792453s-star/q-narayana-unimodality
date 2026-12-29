module

public import Narayana.Shift
public import Narayana.Oscillation

@[expose] public section

noncomputable section
namespace Narayana.Wing
open Finset Real MeasureTheory Arc
open scoped Topology

/-! A second saddle argument for the range to the left of the
central arc. Radii are exp(-u/m) = exp(-1/M). -/

structure Base (m a b : ℕ) : Prop where
  big : 108 ≤ m
  bp : 0 < b
  ba : b ≤ a
  am : a < m

structure Scale (m a b : ℕ) (u M : ℝ) : Prop extends Base m a b where
  low : 0.86 ≤ u
  wide : 21 ≤ M
  eq : (m:ℝ) = u*M

variable {m a b : ℕ} {i : ℕ ⊕ ℕ} {u M : ℝ}

theorem Base.mp (h : Base m a b) : 0 < m := by linarith [h.big]
theorem Base.mbig (h : Base m a b) : 108 ≤ (m:ℝ) := by exact_mod_cast h.big
theorem Base.mn (h : Base m a b) : 0 < (m:ℝ) := by linarith [h.mbig]
theorem Base.bm (h : Base m a b) : b ≤ m := h.ba.trans h.am.le
theorem Scale.up (r : Scale m a b u M) : 0 < u := by linarith [r.low]
theorem Scale.Mp (r : Scale m a b u M) : 0 < M := by linarith [r.wide]

def xx (m : ℕ) (u : ℝ) (i : ℕ ⊕ ℕ) := u*leftEnd m i
def yy (m a b : ℕ) (u : ℝ) (i : ℕ ⊕ ℕ) := u*rightEnd m a b i
def bracket (m a b : ℕ) (u : ℝ) (f : ℝ → ℝ) :=
  ∑ i ∈ keys m b, (f (xx m u i) - f (yy m a b u i))

theorem Base.xpos (h : Base m a b) (hu : 0 < u) (hi : i ∈ keys m b) :
    0 < xx m u i := mul_pos hu (ends h.bp h.ba h.am hi).1

theorem Base.xle (h : Base m a b) (hu : 0 < u) (hi : i ∈ keys m b) :
    xx m u i ≤ u := mul_le_of_le_one_right hu.le (ends h.bp h.ba h.am hi).2.1

theorem Base.xy (h : Base m a b) (hu : 0 < u) (hi : i ∈ keys m b) :
    xx m u i ≤ yy m a b u i := mul_le_mul_of_nonneg_left (ends h.bp h.ba h.am hi).2.2.1 hu.le

theorem Base.ypos (h : Base m a b) (hu : 0 < u) (hi : i ∈ keys m b) :
    0 < yy m a b u i := (h.xpos hu hi).trans_le (h.xy hu hi)

def grid (M : ℝ) (j : ℕ) := ((j+1:ℕ):ℝ)/M

theorem mult_grid (hm : (m:ℝ) = u*M) (hu : 0 < u) (hM : 0 < M) (j : ℕ) :
    u*stepX m j = grid M j := by
  rw [stepX,grid,hm]
  field_simp

theorem Scale.grid₁ (r : Scale m a b u M) (j : ℕ) :
    xx m u (.inl j) = grid M j := mult_grid r.eq r.up r.Mp j

theorem Scale.grid₂ (r : Scale m a b u M) (j : ℕ) :
    xx m u (.inr j) = grid M j := mult_grid r.eq r.up r.Mp j

theorem Scale.gridY (r : Scale m a b u M) (j : ℕ) :
    u + grid M j ≤ yy m a b u (.inl j) := by
  rw [← r.grid₁]
  change u+u*stepX m j ≤ u*stepY m a b j
  linarith [mul_le_mul_of_nonneg_left (stepY_ge r.toBase.mp a b j) r.up.le]

def cothTerm (x : ℝ) := (x/2)*cosh (x/2)/sinh (x/2)
def radial (m a b : ℕ) (u : ℝ) := -bracket m a b u cothTerm
def axisSum (m a b : ℕ) (u : ℝ) :=
  ∑ i ∈ keys m b, (Real.log (sinh (yy m a b u i/2)) - Real.log (sinh (xx m u i/2)))

theorem log_sinh_deriv {x : ℝ} (hu : 0 < u) (hx : 0 < x) :
    HasDerivAt (fun s : ℝ => Real.log (sinh (s*x/2))) (cothTerm (u*x)/u) u := by
  have hp := Real.sinh_pos_iff.mpr (by positivity : 0 < u*x/2)
  convert ((((hasDerivAt_id' u).mul_const x).div_const 2).sinh.log hp.ne') using 1
  unfold cothTerm
  field_simp

theorem Base.deriv (h : Base m a b) (hu : 0 < u) :
    HasDerivAt (axisSum m a b) (radial m a b u/u) u := by
  have e : radial m a b u/u =
      ∑ i ∈ keys m b, (cothTerm (yy m a b u i)/u - cothTerm (xx m u i)/u) := by
    simp only [radial,bracket,Finset.sum_div,← Finset.sum_neg_distrib,sub_div,neg_sub]
  rw [e]
  unfold axisSum
  refine HasDerivAt.fun_sum fun i hi => ?_
  obtain ⟨hx,_,hy,_⟩ := ends h.bp h.ba h.am hi
  exact (log_sinh_deriv hu (hx.trans_le hy)).fun_sub (log_sinh_deriv hu hx)

theorem Base.sum_log (h : Base m a b) (hu : 0 < u) :
    Real.log ‖H m a b u‖ = axisSum m a b u := by
  rw [H,P_pairs h.mp (show 0 < (u:ℂ).re from hu) h.bm,norm_prod,
    Real.log_prod (fun i hi => norm_ne_zero_iff.mpr
      (pair_ne (ends h.bp h.ba h.am hi).1
        ((ends h.bp h.ba h.am hi).1.trans_le (ends h.bp h.ba h.am hi).2.2.1)
        (show 0 < (u:ℂ).re from hu)))]
  refine sum_congr rfl fun i hi => ?_
  have hx := Real.sinh_pos_iff.mpr (div_pos (h.xpos hu hi) (by norm_num : (0:ℝ) < 2))
  have hy := Real.sinh_pos_iff.mpr (div_pos (h.ypos hu hi) (by norm_num : (0:ℝ) < 2))
  unfold xx at hx ⊢
  unfold yy at hy ⊢
  rw [pair,norm_div,sh_axis,sh_axis,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hy,abs_of_pos hx,Real.log_div hy.ne' hx.ne']

theorem Base.radial_eq (h : Base m a b) (hu : 0 < u) :
    radial m a b u = u*tilt (pool m a b) u := by
  have hm := pool_mix h.bp h.ba h.am
  have he := pool_models h.bp h.ba h.am
  let v := variance m ((a:ℝ)/m) ((b:ℝ)/m)
  let t := tilt (pool m a b) u
  let f := fun s => axisSum m a b s - (s-u)*t - v/2*(s-u)^2
  have e : IsLocalMax f u := by
    filter_upwards [eventually_gt_nhds hu] with s hs
    suffices h₁ : axisSum m a b s - axisSum m a b u - (s-u)*t ≤ v/2*(s-u)^2 by
      show f s ≤ f u
      unfold f
      linarith
    have h₂ := he _ (show 0 < (s:ℂ).re from hs) (safe_axis s) _ hu
    apply_fun (fun z : ℂ => Real.log ‖z‖) at h₂
    change Real.log ‖H m a b s / H m a b u‖ = _ at h₂
    rw [norm_div,Real.log_div (norm_ne_zero_iff.mpr (H_axis_ne _ _ _ _))
      (norm_ne_zero_iff.mpr (H_axis_ne _ _ _ _)),h.sum_log hs,h.sum_log hu,
      log_axis hm,log_axis hm,Complex.norm_exp,Real.log_exp,Complex.sub_re,
      Complex.ofReal_re,Complex.ofReal_re] at h₂
    rw [h₂]
    exact axis_bound hm hu.le hs.le
  have hd := (hasDerivAt_id' u).sub_const u
  have h₁ := e.hasDerivAt_eq_zero (((h.deriv hu).fun_sub
    (hd.mul_const t)).fun_sub ((hd.fun_pow 2).const_mul (v/2)))
  norm_num at h₁
  field_simp at h₁
  unfold t at h₁
  linarith

theorem Base.radial_cont (h : Base m a b) : ContinuousOn (radial m a b) (Set.Ioi 0) := by
  unfold radial bracket
  apply ContinuousOn.neg
  refine continuousOn_finsetSum _ fun i hi u hu => ?_
  apply ContinuousAt.continuousWithinAt
  have hx := Real.sinh_pos_iff.mpr (div_pos (h.xpos hu hi) (by norm_num : (0:ℝ) < 2))
  have hy := Real.sinh_pos_iff.mpr (div_pos (h.ypos hu hi) (by norm_num : (0:ℝ) < 2))
  unfold cothTerm
  apply ContinuousAt.sub
  · exact ContinuousAt.div (by unfold xx; fun_prop) (by unfold xx; fun_prop) hx.ne'
  · exact ContinuousAt.div (by unfold yy; fun_prop) (by unfold yy; fun_prop) hy.ne'

end Narayana.Wing
