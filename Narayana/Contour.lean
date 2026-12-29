module

public import Narayana.Shape
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

noncomputable section
namespace Narayana.Arc
open Finset Real MeasureTheory
open scoped Topology

/-!
Contour extraction, proved using a finite antiderivative. We can move
the last vertical line because the imaginary part of the primitive at
height πN is independent of the real coordinate.
-/
def pt (s t : ℝ) : ℂ := (s:ℂ) + t * Complex.I
@[simp] theorem pt_re (s t : ℝ) : (pt s t).re = s := by simp [pt]
@[simp] theorem pt_im (s t : ℝ) : (pt s t).im = t := by simp [pt]
@[simp] theorem pt_zero (s : ℝ) : pt s 0 = s := by simp [pt]
theorem pt_cont_v (s : ℝ) : Continuous (pt s) := by unfold pt; fun_prop
theorem pt_cont_h (t : ℝ) : Continuous (fun s => pt s t) := by unfold pt; fun_prop

def vert (f : ℂ → ℂ) (s a b : ℝ) : ℝ := ∫ t in a..b, (f (pt s t)).re
def horiz (f : ℂ → ℂ) (t a b : ℝ) : ℝ := ∫ s in a..b, (f (pt s t)).im
def contour (f : ℂ → ℂ) (N u : ℝ) : ℝ :=
  vert f u 0 1.3 + vert f u 1.3 π + horiz f π u 1 + vert f 1 π (π*N)

theorem hasIm {f : ℝ → ℂ} {x : ℝ} {g : ℂ} (h : HasDerivAt f g x) :
    HasDerivAt (fun y => (f y).im) g.im x :=
  Complex.imCLM.hasFDerivAt.comp_hasDerivAt x h

theorem vert_eq {f g : ℂ → ℂ} (h : ∀ w, HasDerivAt g (f w) w) (hc : Continuous f)
    (s a b : ℝ) : vert f s a b = (g (pt s b)).im - (g (pt s a)).im := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun t => (g (pt s t)).im)
  · intro x _
    have hd : HasDerivAt (pt s) Complex.I x := by
      simpa only [pt, Complex.ofReal_one,one_mul] using! ((((hasDerivAt_id' x).ofReal_comp).mul_const Complex.I).const_add (s:ℂ))
    simpa [Function.comp_def,Complex.mul_im] using hasIm ((h _).comp x hd)
  · exact (Complex.continuous_re.comp (hc.comp (pt_cont_v s))).intervalIntegrable _ _

theorem horiz_eq {f g : ℂ → ℂ} (h : ∀ w, HasDerivAt g (f w) w) (hc : Continuous f)
    (t a b : ℝ) : horiz f t a b = (g (pt b t)).im - (g (pt a t)).im := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun s => (g (pt s t)).im)
  · intro x _
    have hd : HasDerivAt (fun s => pt s t) 1 x := by
      simpa [pt] using ((hasDerivAt_id' x).ofReal_comp.add_const ((t:ℂ)*Complex.I))
    simpa [Function.comp_def] using hasIm ((h _).comp x hd)
  · exact (Complex.continuous_im.comp (hc.comp (pt_cont_h t))).intervalIntegrable _ _

theorem contour_eq {f g : ℂ → ℂ} (h : ∀ w, HasDerivAt g (f w) w) (hc : Continuous f)
    (N u : ℝ) : contour f N u = (g (pt 1 (π*N))).im - (g (pt u 0)).im := by
  rw [contour,vert_eq h hc,vert_eq h hc,horiz_eq h hc,vert_eq h hc]
  ring

theorem contour_scale (c : ℝ) (f : ℂ → ℂ) (N u : ℝ) :
    contour (fun w => (c:ℂ) * f w) N u = c * contour f N u := by
  simp only [contour,vert,horiz,Complex.re_ofReal_mul,Complex.im_ofReal_mul,
    intervalIntegral.integral_const_mul,mul_add]

end Narayana.Arc
