module

public import Narayana.Hyperbolic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section

noncomputable section
namespace Narayana.Arc
open Finset Real MeasureTheory
open scoped Topology

/-! Real estimates used for the small sinh factor. -/

theorem increasing {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ x ∈ Set.Icc a b, ∃ y : ℝ, HasDerivAt f y x ∧ 0 ≤ y) : f a ≤ f b := by
  have hd : ∀ x ∈ Set.Icc a b, DifferentiableAt ℝ f x := by
    intro x hx
    obtain ⟨_,h',_⟩ := h x hx
    exact h'.differentiableAt
  have hm : MonotoneOn f (Set.Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hd x (interior_subset hx)).differentiableWithinAt
    · intro x hx
      obtain ⟨y,hy,hy'⟩ := h x (interior_subset hx)
      rwa [hy.deriv]
  exact hm (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab

theorem decreasing {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ x ∈ Set.Icc a b, ∃ y : ℝ, HasDerivAt f y x ∧ y ≤ 0) : f b ≤ f a := by
  apply neg_le_neg_iff.mp
  apply increasing (f:=fun x => -f x) hab
  intro x hx
  obtain ⟨v,hv,hv'⟩ := h x hx
  exact ⟨_,hv.neg,neg_nonneg.mpr hv'⟩

theorem sinh_le_xcosh {x : ℝ} (hx : 0 ≤ x) : sinh x ≤ x*cosh x := by
  let f := fun z : ℝ => z*cosh z - sinh z
  have h : f 0 ≤ f x := by
    apply increasing hx
    intro z hz
    have hp := mul_nonneg hz.1 (Real.sinh_nonneg_iff.mpr hz.1)
    exact ⟨_,((hasDerivAt_id' z).mul (Real.hasDerivAt_cosh z)).sub
      (Real.hasDerivAt_sinh z),by linarith⟩
  simpa [f,sub_nonneg] using h

theorem sinh_scale {x y : ℝ} (hx : 0 < x) (hy : x ≤ y) : sinh x * y ≤ sinh y * x := by
  have e : sinh x/x ≤ sinh y/y := by
    apply increasing (f:=fun z => sinh z/z) hy
    intro z hz
    have hp := hx.trans_le hz.1
    exact ⟨_,(Real.hasDerivAt_sinh z).div (hasDerivAt_id' z) hp.ne',
      div_nonneg (by linarith [sinh_le_xcosh hp.le]) (sq_nonneg _)⟩
  exact (div_le_div_iff₀ hx (hx.trans_le hy)).mp e

theorem cosh_small {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 0.008) : cosh x ≤ 1.005 := by
  rw [Real.cosh_eq]
  have h : Real.exp x ≤ 1/0.992 :=
    (Real.exp_bound_div_one_sub_of_interval hx (by linarith)).trans
      (one_div_le_one_div_of_le (by norm_num) (by linarith))
  linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)]

theorem sinh_small {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 0.008) : sinh x ≤ 1.005*x :=
  (sinh_le_xcosh hx).trans (by rw [mul_comm]; gcongr; exact cosh_small hx hx')

theorem small_arg {N x : ℝ} (hN : 108 ≤ N) (hx : 0 ≤ x) (hx' : x ≤ 1.6) :
    0 ≤ x/(2*N) ∧ x/(2*N) ≤ 0.008 := by
  have hn : 0 < 2*N := by linarith
  exact ⟨div_nonneg hx hn.le,(div_le_iff₀ hn).mpr (by linarith)⟩

theorem pref_pt (N s t : ℝ) :
    pref N (pt s t) =
      2 * (N:ℂ) * Complex.sinh (pt (s/(2*N)) (t/(2*N))) := by
  rw [pref]
  unfold pt
  push_cast
  congr 2
  ring

theorem norm_pref_sq (N s t : ℝ) :
    ‖pref N (pt s t)‖ ^ 2 =
      (2*N*sinh (s/(2*N)))^2 + (2*N*sin (t/(2*N)))^2 := by
  rw [pref_pt,norm_mul,← Complex.ofReal_ofNat (n:=2),← Complex.ofReal_mul,Complex.norm_real,
    Real.norm_eq_abs,mul_pow,sq_abs,norm_sinh_pt]
  ring

theorem pref_sinh {N s : ℝ} (hN : 108 ≤ N) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    s ≤ 2*N*sinh (s/(2*N)) ∧ 2*N*sinh (s/(2*N)) ≤ 1.005*s := by
  obtain ⟨hl,hu⟩ := small_arg hN hs (by linarith)
  have hn : 0 < 2*N := by linarith
  have he := mul_div_cancel₀ s hn.ne'
  constructor
  · exact he.symm.trans_le (mul_le_mul_of_nonneg_left (Real.self_le_sinh_iff.mpr hl) hn.le)
  · exact (mul_le_mul_of_nonneg_left (sinh_small hl hu) hn.le).trans_eq (by rw [mul_left_comm,he])

theorem pref_short {N s t : ℝ} (hN : 108 ≤ N) (hs : 0 ≤ s) (hs' : s ≤ 1) (ht : 0 ≤ t)
    (ht' : t ≤ π) : ‖pref N (pt s t)‖ ≤ 4 := by
  obtain ⟨h₁,h₂⟩ := pref_sinh hN hs hs'
  have hn : 0 < 2*N := by linarith
  have h₃ : |2*N*sin (t/(2*N))| ≤ t := by
    rw [abs_mul,abs_of_pos hn]
    exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_abs) hn.le).trans_eq
      (by rw [abs_of_nonneg (div_nonneg ht hn.le),mul_div_cancel₀ _ hn.ne'])
  have h₄ := pow_le_pow_left₀ (abs_nonneg _) (h₃.trans (ht'.trans Real.pi_lt_d2.le)) 2
  rw [sq_abs] at h₄
  have h₅ := pow_le_pow_left₀ (hs.trans h₁) (show 2*N*sinh (s/(2*N)) ≤ 1.005 by linarith) 2
  nlinarith [norm_pref_sq N s t]

theorem pref_long {N s : ℝ} (hN : 108 ≤ N) (hs : 0 ≤ s) (hs' : s ≤ 1) (t : ℝ) :
    ‖pref N (pt s t)‖ ≤ 2.01*N := by
  obtain ⟨h₁,h₂⟩ := pref_sinh hN hs hs'
  have hn : 0 < 2*N := by linarith
  have h₃ : |2*N*sin (t/(2*N))| ≤ 2*N := by
    rw [abs_mul,abs_of_pos hn]
    exact mul_le_of_le_one_right hn.le (Real.abs_sin_le_one _)
  have h₄ := pow_le_pow_left₀ (abs_nonneg _) h₃ 2
  rw [sq_abs] at h₄
  have h₅ := pow_le_pow_left₀ (hs.trans h₁) (show 2*N*sinh (s/(2*N)) ≤ 1.005 by linarith) 2
  nlinarith [norm_pref_sq N s t,show (108:ℝ)^2 ≤ N^2 by gcongr,
    norm_nonneg (pref N (pt s t))]

end Narayana.Arc
