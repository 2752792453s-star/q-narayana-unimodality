module

public import Narayana.Height

@[expose] public section

noncomputable section
namespace Narayana.Wing
open Finset Real MeasureTheory Arc
open scoped Topology

/-! Lower bounds for the attenuation. This proof also treats a
numerator frequency beyond the first zero of sine. -/
variable {x y z t c v p : ℝ}

def damp (z x : ℝ) := z^2*(1-x^2*z^2/12)/(1+z^2)
def sat (x : ℝ) := x/(1+x)

theorem sat_le {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) : sat r ≤ sat s := by
  have := hr.trans hrs
  rw [sat,sat,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem damp_le (hx : 0 < x) (hz : 0 ≤ z) : damp z x ≤ sat (chord x z) := by
  have hn := chord_nn x z
  exact div_le_div₀ hn (chord_low hx hz) (by positivity) (add_le_add_right (chord_le x z) _)

theorem loss_log {h k : ℝ} (hh : 0 ≤ h) (hk : 0 ≤ k) :
    (h-k)/(1+h) ≤ Real.log (1+h) - Real.log (1+k) := by
  rw [← Real.log_div (by positivity) (by positivity)]
  apply le_trans _ (Real.one_sub_inv_le_log_of_pos (by positivity))
  rw [inv_div]
  exact le_of_eq (by field_simp; ring)

theorem ell_sat (hx : 0 < x) (t : ℝ) :
    f₂ x*sat (chord x t) ≤ 2*ell t x := by
  have h := loss_log (height_nn x t) (le_refl (0:ℝ))
  rw [sub_zero,add_zero,Real.log_one,sub_zero,← ell_eq hx] at h
  refine le_trans ?_ h
  rw [sat,← mul_div_assoc,← height]
  have hn := height_nn x t
  exact div_le_div_of_nonneg_left hn (by positivity)
    (add_le_add_right (mul_le_of_le_one_left (chord_nn _ _) (f₂_le hx)) _)

theorem pair_sat (hx : 0 < x) (hy : x ≤ y) (ht : 0 ≤ t) (hπ : x*t ≤ π) :
    (f₂ x-f₂ y)*sat (chord x t) ≤ 2*(ell t x-ell t y) := by
  rw [mul_sub,ell_eq hx,ell_eq (hx.trans_le hy)]
  apply le_trans _ (loss_log (height_nn x t) (height_nn y t))
  have h₁ := mul_le_mul_of_nonneg_left (chord_dec hx hy ht hπ) (f₂_pos (hx.trans_le hy)).le
  have h₂ := mul_nonneg (sub_nonneg.mpr (f₂_dec hx hy)) (chord_nn x t)
  have h₃ := height_nn x t
  rw [sat,← mul_div_assoc]
  apply div_le_div₀ _ _ (show 0 < 1 + height t x by linarith only [h₃]) (add_le_add_right
    (mul_le_of_le_one_left (chord_nn _ _) (f₂_le hx)) _)
  all_goals unfold height; linarith

theorem pair_nonneg (hx : 0 < x) (hy : x ≤ y) (ht : 0 ≤ t) (hπ : x*t ≤ π) :
    0 ≤ ell t x - ell t y := by
  have hh : 0 ≤ sat (chord x t) := by have := chord_nn x t; unfold sat; positivity
  linarith [pair_sat hx hy ht hπ,mul_nonneg (sub_nonneg.mpr (f₂_dec hx hy)) hh]

theorem one_damp (hx : 0 < x) (hz : 0 ≤ z) (ht : z ≤ t) (hπ : x*t ≤ π) :
    f₂ x*damp z x ≤ 2*ell t x := by
  exact (mul_le_mul_of_nonneg_left
    ((damp_le hx hz).trans (sat_le (chord_nn _ _) (chord_inc hx hz ht hπ)))
    (f₂_pos hx).le).trans (ell_sat hx t)

theorem pair_damp (hx : 0 < x) (hy : x ≤ y) (hz : 0 ≤ z) (ht : z ≤ t) (hπ : x*t ≤ π) :
    (f₂ x-f₂ y)*damp z x ≤ 2*(ell t x-ell t y) := by
  exact (mul_le_mul_of_nonneg_left
    ((damp_le hx hz).trans (sat_le (chord_nn _ _) (chord_inc hx hz ht hπ)))
    (sub_nonneg.mpr (f₂_dec hx hy))).trans (pair_sat hx hy (hz.trans ht) hπ)

theorem damp_dec (hx : 0 < x) (hy : x ≤ y) (z : ℝ) : damp z y ≤ damp z x := by
  unfold damp
  gcongr

def edge (z c : ℝ) := sat (z^2 * (1-c^2*z^2/24)^2)

theorem edge_le (hx : 0 < x) (hc : x ≤ c) (hz : 0 ≤ z) (hv : 0 ≤ 1-c^2*z^2/24) :
    edge z c ≤ sat (chord x z) := by
  apply sat_le (by positivity)
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg z)
  have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx.le hc 2) (sq_nonneg z)
  exact pow_le_pow_left₀ hv (by linarith [sinc_lower (show 0 ≤ x*z/2 by positivity)]) 2

theorem pair_edge (hx : 0 < x) (hy : x ≤ y) (hz : 0 ≤ z) (ht : z ≤ t) (hπ : x*t ≤ π)
    (hc : x ≤ c) (hv : 0 ≤ 1-c^2*z^2/24) :
    (f₂ x-f₂ y)*edge z c ≤ 2*(ell t x-ell t y) := by
  exact (mul_le_mul_of_nonneg_left
    ((edge_le hx hc hz hv).trans (sat_le (chord_nn _ _) (chord_inc hx hz ht hπ)))
    (sub_nonneg.mpr (f₂_dec hx hy))).trans (pair_sat hx hy (hz.trans ht) hπ)

end Narayana.Wing
