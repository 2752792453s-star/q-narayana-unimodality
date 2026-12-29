module

public import Narayana.ArcIncrement

@[expose] public section

noncomputable section
namespace Narayana.Wing
open Finset Real MeasureTheory Arc
open scoped Topology

/-! Between the Gaussian estimate and frequency π in the m-scale.
Each subinterval uses a fixed lower bound for the extra loss. -/

def bonus (l c z : ℝ) := (l^2*z^2/12)*108*(1-c^2/12)

variable {m a b : ℕ} {u M l c r ρ i j K C d s e : ℝ} (h : Close m a b u M)
include h

theorem Close.mid_order : 0.6 ≤ π/u := by
  rw [le_div_iff₀ h.toScale.up]
  linarith [h.high,Real.pi_gt_three]

theorem Close.band_piece (hf : Continuous (pathValue m a b u M))
    (hl : 0 ≤ l) (hl' : l ≤ u) (hc : u ≤ c) (hc₂ : c ≤ 2)
    (hr : 0 < r) (hr' : r ≤ spread m a b u)
    (hρ : 0 < ρ) (hρ' : ρ*totalY m a b u ≤ spread m a b u)
    (hi : 0 ≤ i) (hi' : 0 ≤ 1-c^2*i^2/24) (hl₂ : l^2*i^2 ≤ 36)
    (hk : 0 ≤ K) (hk' : 1/ρ ≤ K^2*(r+bonus l c i))
    (hd : d*(1+l^2*i^2/12)*2 ≤ edge i c)
    (hij : i ≤ j) (hc₀ : 0 ≤ C) (hc₁ : 1+j^2 ≤ C^2)
    (hd' : 1 ≤ d*(r+bonus l c i)) (hm : Real.exp (-d*(r+bonus l c i)) ≤ s)
    (he : (j-i)*K*C*(r+bonus l c i)*s ≤ e) :
    -e ≤ area (pathValue m a b u M) (totalY m a b u)
      (clip 0.6 (π/u) i) (clip 0.6 (π/u) j) := by
  have hc₃ : 0 ≤ c := h.toScale.up.le.trans hc
  have hb : 0 ≤ bonus l c i := by
    have h₁ : 0 ≤ 1-c^2/12 := by linarith [pow_le_pow_left₀ hc₃ hc₂ 2]
    unfold bonus
    positivity
  have h₁ := add_pos_of_pos_of_nonneg hr hb
  have h₂' : r+bonus l c i ≤ spread m a b u+bonus l c i := add_le_add_left hr' _
  have h₃ : totalY m a b u ≤ 1/ρ*(spread m a b u+bonus l c i) := by
    rw [one_div,inv_mul_eq_div,le_div_iff₀ hρ]
    linarith
  have B : Bands m a b u M (totalY m a b u) (spread m a b u+bonus l c i)
      (r+bonus l c i) K 0.6 (π/u) :=
    ⟨hf,h₂',h₁,h.toScale.Mp,root_bound h₁ h₂' hk h₃ hk',hk,by norm_num,h.mid_order⟩
  refine B.piece hij hc₀ hc₁ hd' hm he ?_
  intro t _ ht hz _
  have hx := h.drop hl hl' hc hc₂ hi hi' hl₂ hz ht
  rw [← spread_eq,← bonus] at hx
  have hy := mul_le_mul_of_nonneg_left hd (h₁.le.trans h₂')
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (1+l^2*i^2/12)*2)
  linarith only [hx,hy]


theorem Close.inside (hf : Continuous (pathValue m a b u M)) (hu : u ≤ 1.2) :
    -0.4 ≤ area (pathValue m a b u M) (totalY m a b u) 0.6 (π/u) := by
  have e1 := h.band_piece (l:=0.86) (c:=1.2) (r:=10) (ρ:=0.778)
    (i:=0.6) (j:=0.75) (K:=0.3259) (C:=1.25) (d:=0.12536) (s:=0.2193793) (e:=0.1624)
    hf (by norm_num) h.low hu (by norm_num) (by norm_num) h.absolute.1
    (by norm_num) (h.relative_low hu) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [bonus]) (by norm_num [edge,sat]) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [bonus])
    (by apply exp_hi 2 <;> norm_num [taylor,bonus]) (by norm_num [bonus])
  have e2 := h.band_piece (l:=0.86) (c:=1.2) (r:=10) (ρ:=0.778)
    (i:=0.75) (j:=0.9) (K:=0.311) (C:=1.346) (d:=0.16639) (s:=0.1095755) (e:=0.0915)
    hf (by norm_num) h.low hu (by norm_num) (by norm_num) h.absolute.1
    (by norm_num) (h.relative_low hu) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [bonus]) (by norm_num [edge,sat]) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [bonus])
    (by apply exp_hi 3 <;> norm_num [taylor,bonus]) (by norm_num [bonus])
  have e3 := h.band_piece (l:=0.86) (c:=1.2) (r:=10) (ρ:=0.778)
    (i:=0.9) (j:=1.1) (K:=0.2953) (C:=1.487) (d:=0.20145) (s:=0.0513384) (e:=0.0665)
    hf (by norm_num) h.low hu (by norm_num) (by norm_num) h.absolute.1
    (by norm_num) (h.relative_low hu) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [bonus]) (by norm_num [edge,sat]) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [bonus])
    (by apply exp_hi 3 <;> norm_num [taylor,bonus]) (by norm_num [bonus])
  have e4 := h.band_piece (l:=0.86) (c:=1.2) (r:=10) (ρ:=0.778)
    (i:=1.1) (j:=1.35) (K:=0.2743) (C:=1.681) (d:=0.23728) (s:=0.0173602) (e:=0.0342)
    hf (by norm_num) h.low hu (by norm_num) (by norm_num) h.absolute.1
    (by norm_num) (h.relative_low hu) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [bonus]) (by norm_num [edge,sat]) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [bonus])
    (by apply exp_hi 5 <;> norm_num [taylor,bonus]) (by norm_num [bonus])
  have e5 := h.band_piece (l:=0.86) (c:=1.2) (r:=10) (ρ:=0.778)
    (i:=1.35) (j:=1.75) (K:=0.2494) (C:=2.016) (d:=0.26571) (s:=0.0041168) (e:=0.0172)
    hf (by norm_num) h.low hu (by norm_num) (by norm_num) h.absolute.1
    (by norm_num) (h.relative_low hu) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [bonus]) (by norm_num [edge,sat]) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [bonus])
    (by apply exp_hi 6 <;> norm_num [taylor,bonus]) (by norm_num [bonus])
  have e6 := h.band_piece (l:=0.86) (c:=1.2) (r:=10) (ρ:=0.778)
    (i:=1.75) (j:=3.66) (K:=0.2145) (C:=3.795) (d:=0.28227) (s:=0.0003763) (e:=0.0164)
    hf (by norm_num) h.low hu (by norm_num) (by norm_num) h.absolute.1
    (by norm_num) (h.relative_low hu) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [bonus]) (by norm_num [edge,sat]) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [bonus])
    (by apply exp_hi 8 <;> norm_num [taylor,bonus]) (by norm_num [bonus])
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
  have hn : π/u ≤ 3.66 := (div_le_iff₀ h.toScale.up).mpr
    (by linarith [Real.pi_lt_d4,h.low])
  rw [clip_left h.mid_order,clip_right h.mid_order hn] at result
  linarith only [result]

theorem Close.outside (hf : Continuous (pathValue m a b u M)) (hu : 1.2 ≤ u) :
    -0.4 ≤ area (pathValue m a b u M) (totalY m a b u) 0.6 (π/u) := by
  have e1 := h.band_piece (l:=1.2) (c:=2) (r:=15) (ρ:=0.65)
    (i:=0.6) (j:=0.8) (K:=0.2915) (C:=1.281) (d:=0.11566) (s:=0.1232366) (e:=0.1667)
    hf (by norm_num) hu h.high (by norm_num) (by norm_num) (h.absolute.2 hu)
    (by norm_num) h.relative (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [bonus]) (by norm_num [edge,sat]) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [bonus])
    (by apply exp_hi 3 <;> norm_num [taylor,bonus]) (by norm_num [bonus])
  have e2 := h.band_piece (l:=1.2) (c:=2) (r:=15) (ρ:=0.65)
    (i:=0.8) (j:=1.1) (K:=0.2738) (C:=1.487) (d:=0.15698) (s:=0.0398858) (e:=0.1001)
    hf (by norm_num) hu h.high (by norm_num) (by norm_num) (h.absolute.2 hu)
    (by norm_num) h.relative (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [bonus]) (by norm_num [edge,sat]) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [bonus])
    (by apply exp_hi 4 <;> norm_num [taylor,bonus]) (by norm_num [bonus])
  have e3 := h.band_piece (l:=1.2) (c:=2) (r:=15) (ρ:=0.65)
    (i:=1.1) (j:=1.5) (K:=0.2459) (C:=1.803) (d:=0.19009) (s:=0.0079259) (e:=0.0358)
    hf (by norm_num) hu h.high (by norm_num) (by norm_num) (h.absolute.2 hu)
    (by norm_num) h.relative (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [bonus]) (by norm_num [edge,sat]) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [bonus])
    (by apply exp_hi 5 <;> norm_num [taylor,bonus]) (by norm_num [bonus])
  have e4 := h.band_piece (l:=1.2) (c:=2) (r:=15) (ρ:=0.65)
    (i:=1.5) (j:=2.62) (K:=0.2114) (C:=2.805) (d:=0.18416) (s:=0.0017618) (e:=0.0403)
    hf (by norm_num) hu h.high (by norm_num) (by norm_num) (h.absolute.2 hu)
    (by norm_num) h.relative (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [bonus]) (by norm_num [edge,sat]) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [bonus])
    (by apply exp_hi 7 <;> norm_num [taylor,bonus]) (by norm_num [bonus])
  have result := e1
  replace result := add_le_add result e2
  rw [area_add hf] at result
  replace result := add_le_add result e3
  rw [area_add hf] at result
  replace result := add_le_add result e4
  rw [area_add hf] at result
  have hn : π/u ≤ 2.62 := (div_le_iff₀ h.toScale.up).mpr
    (by linarith [Real.pi_lt_d4,hu])
  rw [clip_left h.mid_order,clip_right h.mid_order hn] at result
  linarith only [result]

theorem Close.middle (hf : Continuous (pathValue m a b u M)) :
    -0.44 ≤ area (pathValue m a b u M) (totalY m a b u) 0.6 (π/u) := by
  refine le_trans (by norm_num : -(0.44:ℝ) ≤ -0.4) ?_
  rcases le_total u 1.2 with hu | hu
  · exact h.inside hf hu
  exact h.outside hf hu

end Narayana.Wing
