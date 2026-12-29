module

public import Narayana.Shift

@[expose] public section

noncomputable section
namespace Narayana.Arc
open Finset Real MeasureTheory
open scoped Topology

/-! Algebra for the central vertical segment. Here J is the
squared norm of the denominator, with p = z u² and b = z t². -/

def denom (p b : ℝ) := (1+p-b)^2 + 4*p*b
def rfun (p b : ℝ) := (1-3*p-b) / ((1+p)*denom p b)
def ifun (p b : ℝ) := (2-2*p-b) / (denom p b*(1+p)^2)

structure Box (p b : ℝ) : Prop where
  p0 : 0 ≤ p
  p1 : p ≤ 0.171
  b0 : 0 ≤ b
  b1 : b ≤ 0.59
  thin : b ≤ 0.39 ∨ p ≤ 0.01

theorem make_box {z u t : ℝ} (hz : z ∈ window) (hu : 0 ≤ u) (hu' : u ≤ 0.86)
    (ht : 0 ≤ t) (ht' : t ≤ 1.6) (h : t ≤ 1.3 ∨ u ≤ 0.2) : Box (z*u^2) (z*t^2) := by
  have z0 := hz.1
  have z1 := hz.2
  refine ⟨by positivity,le_trans (show z*u^2 ≤ 0.23*0.86^2 by gcongr) (by norm_num),
    by positivity,le_trans (show z*t^2 ≤ 0.23*1.6^2 by gcongr) (by norm_num),?_⟩
  rcases h with h|h
  · exact Or.inl (le_trans (show z*t^2 ≤ 0.23*1.3^2 by gcongr) (by norm_num))
  · exact Or.inr (le_trans (show z*u^2 ≤ 0.23*0.2^2 by gcongr) (by norm_num))

namespace Box
variable {p b : ℝ} (h : Box p b)
include h

theorem bottom : (1-b)^2 ≤ denom p b := by
  unfold denom
  nlinarith [h.p0,h.b0,mul_nonneg h.p0 h.b0]

theorem top : denom p b ≤ (1+p)^2 := by
  unfold denom
  nlinarith [mul_nonneg h.b0 (show 0 ≤ 2-2*p-b by linarith [h.p1,h.b1])]

theorem pos : 0 < denom p b :=
  lt_of_lt_of_le (sq_pos_of_pos (by linarith [h.b1])) h.bottom

theorem r_low : 1-6*p ≤ rfun p b := by
  have hp := h.p0
  have hb := h.b0
  have hd := h.pos
  have hn : 0 ≤ 1-3*p-b := by rcases h.thin with h'|h' <;> linarith [h.p1,h.b1]
  rw [rfun,le_div_iff₀ (by positivity)]
  by_cases he : 1-6*p ≤ 0
  · exact (mul_nonpos_of_nonpos_of_nonneg he (by positivity)).trans hn
  have ha : 0 ≤ 1-5*p-6*p^2 := by
    linarith [mul_nonneg (le_of_not_ge he) (show 0 ≤ 1+p by positivity)]
  have h₂ : 0 ≤ p^2 := sq_nonneg _
  have h₃ : 0 ≤ p^3 := by positivity
  have h₄ : 0 ≤ p^4 := by positivity
  have hc : 0 ≤ 1-3*p-b - (1-6*p)*((1+p)*denom p b) := by
    unfold denom
    rcases h.thin with h'|h'
    · have hu := mul_nonneg (mul_nonneg ha hb) (sub_nonneg.mpr h')
      have he' : 0 ≤ 15*p^2+17*p^3+6*p^4+b*(0.61-10.05*p) := by
        rcases le_total 0 (0.61-10.05*p) with hpos|hneg
        · exact add_nonneg (by positivity) (mul_nonneg hb hpos)
        have hcube : 0.03*p-0.002 ≤ p^3 := by
          linarith [mul_nonneg (sq_nonneg (p-0.1)) (show 0 ≤ p+0.2 by linarith)]
        linarith only [hp,h₄,hcube,sq_nonneg (p-0.114),
          mul_le_mul_of_nonpos_right h' hneg]
      linarith only [hu,he',mul_nonneg h₂ hb,mul_nonneg h₃ hb]
    · have hu := mul_nonneg (mul_nonneg ha hb) (sub_nonneg.mpr h.b1)
      have he' : 0 ≤ 0.41-9.05*p := by linarith
      linarith only [hu,h₂,h₃,h₄,mul_nonneg he' hb,mul_nonneg h₂ hb,mul_nonneg h₃ hb]
  exact sub_nonneg.mp hc

theorem r_high : rfun p b ≤ 1/(1-b) := by
  have hp := h.p0
  have hd := h.pos
  have hh : 0 < 1-b := by linarith [h.b1]
  rw [rfun,div_le_div_iff₀ (by positivity) hh,one_mul]
  exact le_trans (show (1-3*p-b)*(1-b) ≤ (1-b)^2 by nlinarith)
    (h.bottom.trans (le_mul_of_one_le_left hd.le (by linarith)))

theorem i_low : 0 ≤ ifun p b := by
  have hd := h.pos
  exact div_nonneg (by linarith [h.p1,h.b1]) (by positivity)

theorem i_high : ifun p b ≤ 2/(1-b)^2 := by
  have hd := h.pos
  have hp := h.p0
  have hh : 0 < 1-b := by linarith [h.b1]
  unfold ifun
  refine div_le_div₀ (by norm_num) ?_ (by positivity) ?_
  · linarith [h.b0]
  exact h.bottom.trans (le_mul_of_one_le_right hd.le (one_le_pow₀ (by linarith)))

end Box

end Narayana.Arc
