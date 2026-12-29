module

public import Narayana.Harmonic
public import Narayana.Bands

@[expose] public section

noncomputable section
namespace Narayana.Wing
open Finset Real MeasureTheory Arc
open scoped Topology

/-! The geometric sum controls all frequencies π ≤ t ≤ πM. -/

variable {m a b : ℕ} {M t u R : ℝ}

theorem remain_zero (hM : 0 < M) (t : ℝ) :
    remain M t 0 = (1+radius M)/(2*(1-radius M)) *
      (4*radius M*sin (t/M/2)^2/((1-radius M)^2+4*radius M*sin (t/M/2)^2)) := by
  have hr := rad_pos M
  have hp : 0 < 1-radius M := sub_pos.mpr (rad_lt hM)
  have he : (spiral M t).re = radius M*cos (t/M) := by
    rw [spiral,Complex.exp_re,pt_re,pt_im]; rfl
  have hi : (spiral M t).im = radius M*sin (t/M) := by
    rw [spiral,Complex.exp_im,pt_re,pt_im]; rfl
  have hd : cos (t/M) = 1-2*sin (t/M/2)^2 := by
    have hh := Real.cos_two_mul (t/M/2)
    rw [show 2*(t/M/2)=t/M by ring] at hh
    rw [Real.sin_sq,hh]
    ring
  have hn : Complex.normSq (1-spiral M t) = (1-radius M)^2+4*radius M*sin (t/M/2)^2 := by
    rw [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,he,hi]
    linarith [congrArg (fun z => radius M^2*z) (Real.sin_sq_add_cos_sq (t/M)),
      congrArg (fun z => radius M*z) hd]
  rw [remain,pow_zero,pow_zero,one_mul,one_mul,Complex.div_re,hn,Complex.sub_re,Complex.sub_im,
    Complex.one_re,Complex.one_im,he,hi,zero_sub,mul_neg,← sq,mul_pow (radius M) (sin (t/M)),Real.sin_sq (t/M),hd]
  field_simp
  ring

/-- On the long arc the sine is no smaller than it is at 1.57/M.
Using this small endpoint avoids a loss from the chord on [0, π/2]. -/
theorem long_sine (hm : 21 ≤ M) (ht : π ≤ t) (ht' : t ≤ π*M) :
    1.56/M ≤ sin (t/M/2) := by
  have hM : 0 < M := by linarith
  have ha : 0 ≤ 1.57/M := by positivity
  have hb : 1.57/M ≤ 0.075 := (div_le_iff₀ hM).mpr (by linarith)
  have he : 1.57/M ≤ t/M/2 := by
    field_simp
    linarith [Real.pi_gt_d2]
  refine le_trans ?_ (Real.sin_le_sin_of_le_of_le_pi_div_two
    (by linarith [Real.pi_pos]) (by linarith [(div_le_iff₀ hM).mpr ht']) he)
  refine le_trans ?_ (sin_lower3 ha)
  have hh := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hb 2) ha
  have hr : 1.56/M = (1.56/1.57)*(1.57/M) := by ring
  rw [hr]
  linarith

theorem remain_lower (hm : 21 ≤ M) (ht : π ≤ t) (ht' : t ≤ π*M) :
    0.879*M ≤ remain M t 0 := by
  have hM : 0 < M := by linarith
  have hp := sub_pos.mpr (rad_lt hM)
  have hh := Real.add_one_le_exp (-(1/M))
  change -(1/M)+1 ≤ radius M at hh
  have hr : 0.95 ≤ radius M := by
    linarith [show 1/M ≤ 0.05 from (div_le_iff₀ hM).mpr (by linarith)]
  have hv : M*(1-radius M) ≤ 1 := by
    rw [mul_comm,← le_div_iff₀ hM]
    linarith
  have h₁ : 0.975*M ≤ (1+radius M)/(2*(1-radius M)) :=
    (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hz : 1.56*(1-radius M) ≤ sin (t/M/2) := by
    refine le_trans ?_ (long_sine hm ht ht')
    rw [le_div_iff₀ hM]
    linarith
  have he := pow_le_pow_left₀ (by positivity) hz 2
  have h₂ : 0.902 ≤ 4*radius M*sin (t/M/2)^2/((1-radius M)^2+4*radius M*sin (t/M/2)^2) := by
    have := rad_pos M
    rw [le_div_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_right hr (sq_nonneg (sin (t/M/2))),sq_nonneg (sin (t/M/2))]
  rw [remain_zero hM]
  exact le_trans (by linarith : 0.879*M ≤ 0.975*M*0.902)
    (mul_le_mul h₁ h₂ (by norm_num) (by positivity))

theorem Scale.long_harmonic (r : Scale m a b u M) (hu : 2 ≤ u) (ht : π ≤ t) (ht' : t ≤ π*M) :
    (0.879-4.02*Real.exp (-u))*M ≤ fall m a b u t := by
  have hh := sum_le_sum (s:=range m) fun j _ => remain_step r.Mp t j
  rw [sum_range_sub'] at hh
  refine le_trans ?_ (r.raw t)
  linarith [remain_lower r.wide ht ht',remain_upper r.Mp r.eq t,r.large_numer hu t]

theorem Scale.harmonic {q s d : ℝ} (r : Scale m a b u M) (hu : 2 ≤ u)
    (hq : q ≤ u) (hs : Real.exp (-q) ≤ s) (hd : d ≤ 0.879-4.02*s)
    (ht : π ≤ t) (ht' : t ≤ π*M) : d*M ≤ fall m a b u t := by
  refine le_trans ?_ (r.long_harmonic hu ht ht')
  apply mul_le_mul_of_nonneg_right _ r.Mp.le
  linarith [Real.exp_le_exp.mpr (neg_le_neg hq)]

end Narayana.Wing
