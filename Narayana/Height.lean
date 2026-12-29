module

public import Narayana.SincSquare

@[expose] public section

noncomputable section
namespace Narayana.Wing
open Finset Real MeasureTheory Arc
open scoped Topology

/-! Modulus and phase estimates for a single factor and for a pair.
All phase bounds below control derivatives before integration. -/
variable {x y z t : ℝ}

def height (t x : ℝ) := f₂ x * chord x t
def drift (t x : ℝ) := f₃ x * chord x t / (1 + height t x)
def ell (t x : ℝ) := osc 1 t x

theorem height_eq (hx : 0 < x) (t : ℝ) :
    height t x = (sin (x*t/2)/sinh (x/2))^2 := by
  rw [height,f₂,chord_eq hx,← mul_pow]
  congr 1
  have := Real.sinh_pos_iff.mpr (show 0 < x/2 by positivity)
  field_simp

theorem height_nn (x t : ℝ) : 0 ≤ height t x :=
  mul_nonneg (sq_nonneg _) (chord_nn _ _)

theorem height_bound (hx : 0 < x) (t : ℝ) : height t x ≤ t^2 :=
  (mul_le_of_le_one_left (chord_nn x t) (f₂_le hx)).trans (chord_le x t)

theorem height_low (hx : 0 < x) (ht : 0 ≤ t) :
    t^2 - (1+t^2)*t^2*defect x ≤ height t x := by
  have h := mul_le_mul_of_nonneg_left (chord_low hx ht) (f₂_pos hx).le
  have h₁ := mul_le_mul_of_nonneg_left (defect_bound hx) (show 0 ≤ t^4 by positivity)
  unfold height defect at *
  linarith

theorem drift_eq (hx : 0 < x) (t : ℝ) :
    drift t x = cothTerm x * (sin (x*t/2)^2/(sinh (x/2)^2+sin (x*t/2)^2)) := by
  have hs := Real.sinh_pos_iff.mpr (show 0 < x/2 by positivity)
  rw [drift,f₃,mul_assoc,← height,height_eq hx]
  field_simp

theorem drift_nn (hx : 0 < x) (t : ℝ) : 0 ≤ drift t x := by
  have := (f₂_pos hx).trans_le (f₂_f₃ hx)
  have := chord_nn x t
  have := height_nn x t
  unfold drift
  positivity

theorem drift_le (hx : 0 < x) (t : ℝ) : drift t x ≤ f₃ x*t^2 := by
  have := (f₂_pos hx).trans_le (f₂_f₃ hx)
  exact (div_le_self (mul_nonneg this.le (chord_nn _ _))
    (le_add_of_nonneg_right (height_nn _ _))).trans
      (mul_le_mul_of_nonneg_left (chord_le x t) this.le)

theorem drift_close (hx : 0 < x) (ht : 0 ≤ t) :
    0 ≤ t^2/(1+t^2)-drift t x ∧ t^2/(1+t^2)-drift t x ≤ t^2*defect x := by
  have h₀ := height_nn x t
  have hp := chord_nn x t
  constructor
  · rw [sub_nonneg,drift,div_le_div_iff₀ (by positivity) (by positivity)]
    have hs := sinc_upper (show 0 ≤ x*t/2 by positivity)
    have hh := mul_le_mul_of_nonneg_left (defect_upper hx) (sq_nonneg t)
    have hk : 1+t^2*defect x ≤ 1+(x*t/2)^2/3 := by linarith
    have h₁ : chord x t * (1+t^2*defect x) ≤ t^2 := by
      apply (mul_le_mul_of_nonneg_left hk hp).trans
      rw [chord,mul_assoc]
      exact mul_le_of_le_one_right (sq_nonneg t) hs
    have h₂ := mul_le_mul_of_nonneg_right (f₃_le hx)
      (mul_nonneg hp (show 0 ≤ 1+t^2 by positivity))
    unfold defect at h₁
    unfold height
    linarith
  · have h₁ : height t x / (1+t^2) ≤ drift t x := by
      unfold drift
      exact div_le_div₀ (mul_nonneg ((f₂_pos hx).le.trans (f₂_f₃ hx)) hp)
        (mul_le_mul_of_nonneg_right (f₂_f₃ hx) hp) (by positivity)
        (add_le_add_right (height_bound hx t) _)
    apply (sub_le_sub_left h₁ _).trans
    rw [← sub_div,div_le_iff₀ (by positivity)]
    linarith [height_low hx ht]

theorem ell_eq (hx : 0 < x) (t : ℝ) : 2*ell t x = Real.log (1 + height t x) := by
  rw [ell,osc,ratio,height_eq hx,one_mul,mul_comm t x,div_pow,sq_abs,div_pow]
  ring

theorem ell_nn (t x : ℝ) : 0 ≤ ell t x := osc_nonneg _ _ _

theorem ell_upper (hx : 0 < x) (t : ℝ) : 2*ell t x ≤ f₂ x*t^2 := by
  rw [ell_eq hx]
  have hz := height_nn x t
  refine (Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + height t x)).trans ?_
  rw [add_sub_cancel_left]
  exact mul_le_mul_of_nonneg_left (chord_le _ _) (f₂_pos hx).le

theorem ell_turn (hx : 0 < x) (t : ℝ) : 2*ell t x ≤ Real.log (1+t^2) := by
  rw [ell_eq hx]
  have := height_nn x t
  exact Real.log_le_log (by positivity) (by linarith [height_bound hx t])

theorem ell_gap (hx : 0 < x) (ht : 0 ≤ t) (ht' : t < 1) :
    Real.log (1+t^2) - 2*ell t x ≤ t^2*defect x/(1-t^2) := by
  have hs : 0 < 1-t^2 := by nlinarith
  have hz := height_nn x t
  have hd := defect_nn hx
  have h₁ : (1+t^2)*(1-t^2) ≤ 1 + height t x := by linarith [show 0 ≤ t^4 by positivity]
  rw [ell_eq hx,← Real.log_div (by positivity) (by positivity)]
  apply (Real.log_le_sub_one_of_pos (by positivity : 0 < (1+t^2)/(1+height t x))).trans
  rw [sub_le_iff_le_add,div_le_iff₀ (by positivity)]
  have h₂ := mul_le_mul_of_nonneg_left h₁ (div_nonneg
    (mul_nonneg (sq_nonneg t) hd) hs.le)
  rw [← mul_assoc,div_mul_eq_mul_div,div_mul_cancel₀ _ hs.ne'] at h₂
  linarith [height_low hx ht]

end Narayana.Wing
