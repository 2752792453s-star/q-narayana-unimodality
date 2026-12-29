module

public import Narayana.Shrink
public import Narayana.HighWall

@[expose] public section

noncomputable section
namespace Narayana.Wing
open Finset Real MeasureTheory Arc
open scoped Topology

variable {m a b : ℕ} {u M K t l q s A d : ℝ}

theorem shifted_den (hm : 108 ≤ m) (hu : 0 < u) (hs : 1 ≤ s) (hu' : u ≤ s)
    (ht : π ≤ t) (ht' : t ≤ π*m) (hk : 0 ≤ K) (hk' : K ≤ 1)
    (he : K*sinh (s/2)^2 ≤ 0.52^2) (ha : Real.exp (2*A) ≤ 1+3.75*K) :
    A*m ≤ ∑ j ∈ range m, osc u t (stepX m j) := by
  let f := fun j => Real.log (1+3.75*K)/2+(osc 1 t (stepX m j)-0.78)*share K
  have hh : (∑ j ∈ range m, f j) ≤ ∑ j ∈ range m, osc u t (stepX m j) := by
    refine sum_le_sum fun j hj => ?_
    obtain ⟨hx,hx'⟩ := stepX_range (mem_range.mp hj)
    exact chord_lift hk hk' (shrink hu hs hu' hx hx' hk he t)
  have hb : 2*A ≤ Real.log (1+3.75*K) := (Real.le_log_iff_exp_le (by positivity)).mpr ha
  refine le_trans ?_ hh
  simp only [f,sum_add_distrib,← sum_mul,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
  linarith [mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α:=ℝ) m),
    mul_nonneg (sub_nonneg.mpr (denominator hm ht ht')) (share_range hk hk').1]

structure WindowBound (l q K A d : ℝ) : Prop where
  low : 0.86 ≤ l
  high : 1 ≤ q
  zero : 0 ≤ K
  one : K ≤ 1
  coef : K*sinh (q/2)^2 ≤ 0.52^2
  under : Real.exp (2*A) ≤ 1+3.75*K
  over : allowance l ≤ A-d

theorem window_bound {x y z v w : ℝ} (hl : 0.86 ≤ l) (hq : 1 ≤ q)
    (hk : 0 ≤ K) (hk' : K ≤ 1)
    (hx : Real.exp (q/2) ≤ x) (hy : y ≤ Real.exp (-(q/2))) (hc : K*((x-y)/2)^2 ≤ 0.52^2)
    (hu : Real.exp (2*A) ≤ 1+3.75*K)
    (hz : Real.exp (-l) ≤ z) (hv : v ≤ Real.exp (-2*l)) (hw : Real.exp (-3*l) ≤ w)
    (ha : 2*((z-v)/l)+0.85*(w/(3*l)) ≤ A-d) :
    WindowBound l q K A d := by
  refine ⟨hl,hq,hk,hk',?_,hu,?_⟩
  · refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (Real.sinh_nonneg_iff.mpr (by linarith : 0 ≤ q/2)) ?_ 2) hk) hc
    rw [Real.sinh_eq]
    linarith
  have hp : 0 < l := by linarith
  unfold allowance
  refine le_trans ?_ ha
  gcongr

theorem WindowBound.loss (v : WindowBound l q K A d) (h : Close m a b u M)
    (hl : l ≤ u) (hq : u ≤ q) (ht : π/u ≤ t) (ht' : t ≤ π*M) :
    d*m ≤ fall m a b u t := by
  have hu := h.toScale.up
  have h₁ : π ≤ u*t := by linarith [(div_le_iff₀ hu).mp ht]
  have h₂ : u*t ≤ π*m := by rw [h.eq]; linarith [mul_le_mul_of_nonneg_left ht' hu.le]
  have he := shifted_den h.big hu v.high hq h₁ h₂ v.zero v.one v.coef v.under
  have hn := num_allow h.toScale.toBase.mp a b v.low hl (u*t)
  refine le_trans ?_ (h.toScale.long t)
  rw [Arc.loss,sum_sub_distrib]
  linarith [mul_le_mul_of_nonneg_right v.over (Nat.cast_nonneg (α:=ℝ) m)]

end Narayana.Wing
