module

public import Narayana.EulerLimit
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

@[expose] public section

noncomputable section
namespace Narayana.Arc
open Finset Real MeasureTheory
open scoped Topology

/-!
An integral of the logarithmic derivative, taken only in the right
half-plane. No interchange of an infinite sum and a derivative is needed.
-/
open Filter

def Safe (w : ℂ) := ∀ z ∈ window, 0 < (factor w z).re
def ψ (w : ℂ) (z : ℝ) := w^2 / factor w z
def ψr (w : ℂ) (z : ℝ) := (ψ w z).re
def ψi (w : ℂ) (z : ℝ) := (ψ w z).im
def localLog (M : Average) (w : ℂ) := pt (M (ψr w)) (M (ψi w))

theorem safe_pt {s t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1.6) : Safe (pt s t) := by
  intro z hz
  have z0 := hz.1
  have z1 := hz.2
  have hb : z*t^2 ≤ 0.23*1.6^2 := by gcongr
  rw [factor,Complex.add_re,Complex.one_re,Complex.re_ofReal_mul,sq,Complex.mul_re,pt_re,pt_im]
  nlinarith [mul_nonneg z0 (sq_nonneg s)]

theorem safe_axis (s : ℝ) : Safe s := by
  rw [← pt_zero s]
  exact safe_pt le_rfl (by norm_num)

theorem hasRe {f : ℝ → ℂ} {x : ℝ} {g : ℂ} (h : HasDerivAt f g x) :
    HasDerivAt (fun y => (f y).re) g.re x :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h

variable {w : ℂ} {x y : ℝ} (hs : Safe w)
include hs

theorem Safe.ne {z : ℝ} (hz : z ∈ window) : factor w z ≠ 0 :=
  Complex.slitPlane_ne_zero (Complex.mem_slitPlane_iff.mpr (Or.inl (hs _ hz)))

theorem Safe.cont : ContinuousOn (ψ w) window :=
  continuousOn_const.div (by unfold factor; fun_prop) (fun _ hz => hs.ne hz)
theorem Safe.cr : ContinuousOn (ψr w) window := Complex.continuous_re.comp_continuousOn hs.cont
theorem Safe.ci : ContinuousOn (ψi w) window := Complex.continuous_im.comp_continuousOn hs.cont

theorem Safe.deriv {z : ℝ} (hz : z ∈ window) :
    HasDerivAt (fun r : ℝ => Complex.log (factor w r)) (ψ w z) z := by
  have hd := (((hasDerivAt_id' (z:ℂ)).mul_const (w^2)).const_add 1).clog
    (Complex.mem_slitPlane_iff.mpr (Or.inl (hs _ hz)))
  simpa only [factor,ψ,one_mul] using hd.comp_ofReal

theorem log_piece (h : Band x y) (j : ℕ) :
    pt (piece x y (ψr w) j) (piece x y (ψi w) j) =
      Complex.log (factor w (loc y j)) - Complex.log (factor w (loc x j)) := by
  have hd : ∀ z ∈ Set.uIcc (loc x j) (loc y j),
      HasDerivAt (fun r : ℝ => Complex.log (factor w r)) (ψ w z) z := by
    rw [Set.uIcc_of_le (h.ordered j)]
    exact fun z hz => hs.deriv (h.inside j hz)
  apply Complex.ext
  · rw [pt_re,Complex.sub_re,piece]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f:=fun z => (Complex.log (factor w z)).re) (fun z hz => hasRe (hd z hz)) (h.integrable hs.cr j)
  · rw [pt_im,Complex.sub_im,piece]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f:=fun z => (Complex.log (factor w z)).im) (fun z hz => hasIm (hd z hz)) (h.integrable hs.ci j)

theorem log_sum (h : Band x y) :
    HasSum (fun j => Complex.log (factor w (loc y j)) - Complex.log (factor w (loc x j)))
      (localLog (accum x y) w) := by
  simp_rw [← log_piece hs h]
  rw [Complex.hasSum_iff]
  simp only [localLog,pt_re,pt_im]
  exact ⟨(h.summable hs.cr).hasSum,(h.summable hs.ci).hasSum⟩

theorem pair_exp (h : Band x y) (hw : 0 < w.re) :
    pair x y w = (y:ℂ)/x * Complex.exp (localLog (accum x y) w) := by
  rw [pair_sf h hw]
  have ht := (log_sum hs h).tendsto_sum_nat.cexp
  have he (j : ℕ) : Complex.exp (Complex.log (factor w (loc y j)) -
      Complex.log (factor w (loc x j))) = factor w (loc y j) / factor w (loc x j) := by
    rw [Complex.exp_sub,Complex.exp_log (hs.ne (h.inside j ⟨h.ordered j,le_rfl⟩)),
      Complex.exp_log (hs.ne (h.inside j ⟨le_rfl,h.ordered j⟩))]
  simp_rw [Complex.exp_sum,he,prod_div_distrib] at ht
  exact congrArg ((y:ℂ)/x * ·) (tendsto_nhds_unique (ratio_limit h hw) ht)

omit hs in
theorem pool_eq (w : ℂ) (m a b : ℕ) :
    localLog (pool m a b) w =
    ∑ i ∈ keys m b, localLog (accum (leftEnd m i) (rightEnd m a b i)) w := by
  apply Complex.ext <;> simp only [localLog,pt_re,pt_im,Complex.re_sum,Complex.im_sum,pool]

theorem center_exp {m a b : ℕ} (hb : 0 < b) (hba : b ≤ a) (ha : a < m) (hw : 0 < w.re) :
    center m (D m a b) (P m a b) w =
      (∏ i ∈ keys m b, (rightEnd m a b i : ℂ)/leftEnd m i) *
        Complex.exp (localLog (pool m a b) w) := by
  rw [P_pairs (by omega) hw (by omega),pool_eq,Complex.exp_sum,← Finset.prod_mul_distrib]
  exact prod_congr rfl fun i hi => pair_exp hs (rod_band hb hba ha hi) hw

omit hs in
def Models (H : ℂ → ℂ) (M : Average) : Prop :=
  ∀ w : ℂ, 0 < w.re → Safe w → ∀ u : ℝ, 0 < u →
    H w / H u = Complex.exp (localLog M w - localLog M u)

omit hs in
theorem pool_models {m a b : ℕ} (hb : 0 < b) (hba : b ≤ a) (ha : a < m) :
    Models (center m (D m a b) (P m a b)) (pool m a b) := by
  intro w hw hs u hu
  have hn : (∏ i ∈ keys m b, (rightEnd m a b i : ℂ)/leftEnd m i) ≠ 0 := by
    refine prod_ne_zero_iff.mpr fun i hi => ?_
    have h := rod_band hb hba ha hi
    exact div_ne_zero (Complex.ofReal_ne_zero.mpr h.ypos.ne')
      (Complex.ofReal_ne_zero.mpr h.pos.ne')
  rw [center_exp hs hb hba ha hw,center_exp (safe_axis u) hb hba ha hu,
    mul_div_mul_left _ _ hn,Complex.exp_sub]

end Narayana.Arc
