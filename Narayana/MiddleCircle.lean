module

public import Narayana.AngleBands

@[expose] public section

noncomputable section
namespace Narayana.Wing
open Finset Real MeasureTheory Arc
open scoped Topology

/-! Integral argument when 2 ≤ u ≤ 6.5. Only the grid estimate
is separated from this part. -/

theorem setting_two : Setting 216 3.72 0.15 0.38 1.07 0.48 := by
  have hh : Real.exp (-(0.15*3.72^2)/2) ≤ 0.3543 := by apply exp_hi 2 <;> norm_num [taylor]
  constructor <;> norm_num [weight]
  linarith

structure Intermediate (m a b : ℕ) (u M : ℝ) : Prop extends Scale m a b u M where
  lo : 2 ≤ u
  hi : u ≤ 6.5
  points : ∀ {z t : ℝ}, 0 ≤ z → z ≤ 0.85 → z ≤ t → t ≤ π/u →
    (m:ℝ)*z^2*(0.36-0.1*z^2)/(1+z^2) ≤ 2*fall m a b u t

variable {m a b : ℕ} {u M t z d : ℝ} (h : Intermediate m a b u M)
include h

theorem Intermediate.cut : 0.38 ≤ π/u := (le_div_iff₀ h.toScale.up).mpr
  (by linarith [h.hi,Real.pi_gt_three])

theorem Intermediate.central (hf : Continuous (pathValue m a b u M)) :
    0.48 ≤ area (pathValue m a b u M) (2*m) 0 0.38 := by
  have hm := h.toScale.toBase.mbig
  have hc := h.toScale.toBase.mid_control h.toScale.up
  apply setting_two.gain hc (by linarith) h.wide hf
  intro s hs hs'
  have ht : s^2 ≤ 0.38^2 := pow_le_pow_left₀ hs hs' 2
  refine le_trans ?_ (h.points hs (by linarith) le_rfl (hs'.trans h.cut))
  rw [le_div_iff₀ (by positivity)]
  have hp : 0 ≤ (m:ℝ)*s^2 := by positivity
  linarith [mul_le_mul_of_nonneg_left ht hp]

theorem Intermediate.fall_at (hz : 0 ≤ z) (hz' : z ≤ 0.85)
    (hd : d ≤ z^2*(0.36-0.1*z^2)/(2*(1+z^2)))
    (ht : z ≤ t) (ht' : t ≤ π/u) :
    d*m ≤ fall m a b u t := by
  have hh := h.points hz hz' ht ht'
  rw [div_le_iff₀ (by positivity)] at hh
  rw [le_div_iff₀ (by positivity)] at hd
  apply le_of_mul_le_mul_right _ (show 0 < 1+z^2 by positivity)
  linarith [mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (α:=ℝ) m)]

set_option maxHeartbeats 3000000 in
theorem Intermediate.transition (hf : Continuous (pathValue m a b u M)) :
    -0.25 ≤ area (pathValue m a b u M) (2*m) 0.38 (π/u) := by
  have hn := h.toScale.toBase.mbig
  have B : Bands m a b u M (2*m) m 108 0.137 0.38 (π/u) :=
    ⟨hf,hn,by norm_num,h.toScale.Mp,root_bound (by norm_num) hn (by norm_num)
      le_rfl (by norm_num),by norm_num,by norm_num,h.cut⟩
  have e1 := B.piece (i:=0.38) (j:=0.43) (C:=1.089) (d:=0.0218) (s:=0.0950455) (e:=0.0766)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by apply exp_hi 3 <;> norm_num [taylor]) (by norm_num)
    (fun _ _ hq ht _ => h.fall_at (by norm_num) (by norm_num) (by norm_num) ht hq)
  have e2 := B.piece (i:=0.43) (j:=0.5) (C:=1.119) (d:=0.02664) (s:=0.056353) (e:=0.0654)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by apply exp_hi 3 <;> norm_num [taylor]) (by norm_num)
    (fun _ _ hq ht _ => h.fall_at (by norm_num) (by norm_num) (by norm_num) ht hq)
  have e3 := B.piece (i:=0.5) (j:=0.58) (C:=1.157) (d:=0.03349) (s:=0.0268922) (e:=0.0369)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by apply exp_hi 4 <;> norm_num [taylor]) (by norm_num)
    (fun _ _ hq ht _ => h.fall_at (by norm_num) (by norm_num) (by norm_num) ht hq)
  have e4 := B.piece (i:=0.58) (j:=0.7) (C:=1.221) (d:=0.04107) (s:=0.0118603) (e:=0.0258)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by apply exp_hi 5 <;> norm_num [taylor]) (by norm_num)
    (fun _ _ hq ht _ => h.fall_at (by norm_num) (by norm_num) (by norm_num) ht hq)
  have e5 := B.piece (i:=0.7) (j:=0.85) (C:=1.313) (d:=0.05113) (s:=0.0040017) (e:=0.0117)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by apply exp_hi 6 <;> norm_num [taylor]) (by norm_num)
    (fun _ _ hq ht _ => h.fall_at (by norm_num) (by norm_num) (by norm_num) ht hq)
  have e6 := B.piece (i:=0.85) (j:=1.571) (C:=1.863) (d:=0.06034) (s:=0.00148) (e:=0.0295)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by apply exp_hi 7 <;> norm_num [taylor]) (by norm_num)
    (fun _ _ hq ht _ => h.fall_at (by norm_num) (by norm_num) (by norm_num) ht hq)
  have result := e1
  replace result := add_le_add result e2
  rw [area_add hf] at result
  replace result := add_le_add result e3
  rw [area_add hf] at result
  replace result := add_le_add result e4
  rw [area_add hf] at result
  replace result := add_le_add result e5
  rw [area_add hf] at result
  replace result := add_le_add result e6
  rw [area_add hf] at result
  have he : π/u ≤ 1.571 := (div_le_iff₀ h.toScale.up).mpr (by linarith [h.lo,Real.pi_lt_d4])
  rw [clip_left h.cut,clip_right h.cut he] at result
  linarith only [result]

theorem Intermediate.finish (hf : Continuous (pathValue m a b u M)) :
    0 < ∫ t in (0:ℝ)..π*M, (pathValue m a b u M t).re := by
  have hw : 2*(m:ℝ) ≤ 13*M := by
    rw [h.eq]
    linarith [mul_le_mul_of_nonneg_right h.hi h.toScale.Mp.le]
  have h₁ := h.toScale.remote h.lo hw hf
  have h₂ := h.toScale.bridge h.lo h.hi hw hf
  apply area_pos (W:=2*m)
  rw [← area_add hf _ 0 π,← area_add hf _ 0 (π/u),← area_add hf _ 0 0.38]
  linarith [h.central hf,h.transition hf]

end Narayana.Wing
