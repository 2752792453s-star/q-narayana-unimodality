module

public import Narayana.SatCircle

@[expose] public section

noncomputable section
namespace Narayana.Wing
open Finset Real MeasureTheory Arc
open scoped Topology

/-! A common envelope for the three choices of scale.
For small u cancellation between denominator and numerator is essential. -/

variable {m a b : ℕ} {u t W : ℝ}

structure Control (m a b : ℕ) (u W : ℝ) : Prop where
  size : 12 ≤ W
  turn : ∀ t, 0 ≤ t → |phase m a b u t| ≤ W*t^3/3
  mass : ∀ t, 0 ≤ t → t < 1 → 2*fall m a b u t ≤ W*t^2/(1-t^2)

theorem phase_zero (m a b : ℕ) (u : ℝ) : phase m a b u 0 = 0 := by
  simp [phase,bracket,angle]

theorem Base.phase_deriv (h : Base m a b) (hu : 0 < u) (t : ℝ) :
    HasDerivAt (phase m a b u) (bracket m a b u (drift t)) t := by
  let f := fun i s => angle (xx m u i) s - angle (yy m a b u i) s
  let g := fun i => (cothTerm (xx m u i)-drift t (xx m u i))-
    (cothTerm (yy m a b u i)-drift t (yy m a b u i))
  have hd : HasDerivAt (fun s => ∑ i ∈ keys m b, f i s) (∑ i ∈ keys m b, g i) t :=
    HasDerivAt.fun_sum fun i hi => (angle_deriv (h.xpos hu hi) t).fun_sub
      (angle_deriv (h.ypos hu hi) t)
  convert! hd.neg.fun_sub ((hasDerivAt_id' t).const_mul (radial m a b u)) using 1
  simp only [bracket,radial,g,sum_sub_distrib]
  ring

theorem Base.turn (h : Base m a b) (hu : 0 < u)
    (hd : ∀ t, 0 ≤ t → |bracket m a b u (drift t)| ≤ W*t^2) (ht : 0 ≤ t) :
    |phase m a b u t| ≤ W*t^3/3 := by
  have hd' (s : ℝ) := (((hasDerivAt_id' s).fun_pow 3).const_mul W).div_const 3
  rw [abs_le]
  constructor
  · let f := fun s => W*s^3/3 + phase m a b u s
    have he : f 0 ≤ f t := by
      apply increasing ht
      intro s hs
      refine ⟨_,(hd' s).fun_add (h.phase_deriv hu s),?_⟩
      norm_num
      linarith [(abs_le.mp (hd s hs.1)).1]
    simp only [f,phase_zero,zero_pow (by decide : 3≠0),mul_zero,zero_div,add_zero] at he
    linarith
  · let f := fun s => W*s^3/3 - phase m a b u s
    have he : f 0 ≤ f t := by
      apply increasing ht
      intro s hs
      refine ⟨_,(hd' s).fun_sub (h.phase_deriv hu s),?_⟩
      norm_num
      linarith [(abs_le.mp (hd s hs.1)).2]
    simpa [f,phase_zero,sub_nonneg] using he

def totalY (m a b : ℕ) (u : ℝ) := ∑ i ∈ keys m b, defect (yy m a b u i)
def totalX (m b : ℕ) (u : ℝ) := ∑ i ∈ keys m b, defect (xx m u i)

theorem Base.close_control (h : Base m a b) (hu : 0 < u) (hw : 12 ≤ totalY m a b u) :
    Control m a b u (totalY m a b u) := by
  refine ⟨hw,fun t ht => h.turn hu ?_ ht,?_⟩
  · intro s hs
    rw [bracket,totalY,sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
    have h₁ := drift_close (h.xpos hu hi) hs
    have h₂ := drift_close (h.ypos hu hi) hs
    have h₃ : defect (xx m u i) ≤ defect (yy m a b u i) :=
      sub_le_sub_left (f₂_dec (h.xpos hu hi) (h.xy hu hi)) _
    rw [abs_le]
    constructor <;> linarith [mul_le_mul_of_nonneg_left h₃ (sq_nonneg s)]
  intro s hs hs'
  rw [fall,bracket,totalY,mul_sum,sum_mul,Finset.sum_div]
  refine sum_le_sum fun i hi => ?_
  rw [mul_comm (defect _)]
  linarith [ell_turn (h.xpos hu hi) s,ell_gap (h.ypos hu hi) hs hs']

theorem Base.control (h : Base m a b) (hu : 0 < u) (hw : 12 ≤ W)
    (hx : (∑ i ∈ keys m b, f₃ (xx m u i)) ≤ W)
    (hy : (∑ i ∈ keys m b, f₃ (yy m a b u i)) ≤ W) :
    Control m a b u W := by
  refine ⟨hw,fun t ht => h.turn hu ?_ ht,?_⟩
  · intro s _
    rw [abs_le,bracket,sum_sub_distrib]
    have h₁ := sum_nonneg (s:=keys m b) (fun i hi => drift_nn (h.xpos hu hi) s)
    have h₂ := sum_nonneg (s:=keys m b) (fun i hi => drift_nn (h.ypos hu hi) s)
    have h₃ := mul_le_mul_of_nonneg_right hx (sq_nonneg s)
    have h₄ := mul_le_mul_of_nonneg_right hy (sq_nonneg s)
    rw [sum_mul] at h₃ h₄
    have h₅ := (sum_le_sum (s:=keys m b) (fun i hi => drift_le (h.xpos hu hi) s)).trans h₃
    have h₆ := (sum_le_sum (s:=keys m b) (fun i hi => drift_le (h.ypos hu hi) s)).trans h₄
    constructor <;> linarith
  intro s hs hs'
  have hv := mul_le_mul_of_nonneg_right hx (sq_nonneg s)
  refine le_trans ?_ (le_div_self (mul_nonneg (by linarith : 0 ≤ W) (sq_nonneg s))
    (by nlinarith : 0 < 1-s^2) (by linarith [sq_nonneg s]))
  rw [fall,bracket,mul_sum]
  rw [sum_mul] at hv
  refine le_trans (sum_le_sum fun i hi => ?_) hv
  linarith [ell_upper (h.xpos hu hi) s,ell_nn s (yy m a b u i),
    mul_le_mul_of_nonneg_right (f₂_f₃ (h.xpos hu hi)) (sq_nonneg s)]

theorem Base.mid_control (h : Base m a b) (hu : 0 < u) :
    Control m a b u (2*m) := by
  have hc : (∑ _i ∈ keys m b, (1:ℝ)) ≤ 2*m := by
    rw [keys,sum_disjSum]
    simp only [sum_const,card_range,nsmul_eq_mul,mul_one]
    linarith [show (b:ℝ) ≤ m by exact_mod_cast h.bm]
  exact h.control hu (by linarith [h.mbig])
    ((sum_le_sum fun i hi => f₃_le (h.xpos hu hi)).trans hc)
    ((sum_le_sum fun i hi => f₃_le (h.ypos hu hi)).trans hc)

end Narayana.Wing
