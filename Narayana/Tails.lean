module

public import Narayana.FourLegs
public import Narayana.Numerator
public import Narayana.Denominator
public import Narayana.Third

@[expose] public section

noncomputable section
namespace Narayana.Arc
open Finset Real MeasureTheory
open scoped Topology

/-! The three loss estimates are now bounds for the actual integrand. -/

variable {m a b : ℕ} {u v d : ℝ}

theorem upper_kernel (hm : 0 < m) (hb : b ≤ m) (hu : 0 < u)
    {M : Average} (hM : Mix M v) (hH : Models (H m a b) M) (he : tilt M u = d)
    {s : ℝ} (hs : 0 < s) (t : ℝ) {C : ℝ} (hc : ‖pref m (pt s t)‖ ≤ C) :
    ‖kernel m u d (H m a b) (pt s t)‖ ≤
      C*Real.exp (-loss m a b s t + v/2*(s-u)^2) := by
  rw [kernel_norm (H_axis_ne m a b s),Real.exp_add,← mul_assoc C]
  have h₁ := loss_ratio (a:=a) hm hb hs t
  have h₂ := shift_bound hM hH hu hs he
  exact mul_le_mul (mul_le_mul hc h₁ (by positivity) ((norm_nonneg _).trans hc))
    h₂ (by positivity) (mul_nonneg ((norm_nonneg _).trans hc) (Real.exp_pos _).le)

theorem pref_middle {N t : ℝ} (hN : 108 ≤ N) (ht : 0 ≤ t) (ht' : t ≤ 8*π) :
    ‖pref N (pt 1 t)‖ ≤ 26 := by
  obtain ⟨h₁,h₂⟩ := pref_sinh hN zero_le_one le_rfl
  have hn : 0 < 2*N := by linarith
  have h₃ : |2*N*sin (t/(2*N))| ≤ t := by
    rw [abs_mul,abs_of_pos hn]
    exact (mul_le_mul_of_nonneg_left Real.abs_sin_le_abs hn.le).trans_eq
      (by rw [abs_of_nonneg (div_nonneg ht hn.le),mul_div_cancel₀ _ hn.ne'])
  have h₄ := pow_le_pow_left₀ (abs_nonneg _) (h₃.trans (show t ≤ 25.2 by linarith [Real.pi_lt_d2])) 2
  rw [sq_abs] at h₄
  have h₅ := pow_le_pow_left₀ (zero_le_one.trans h₁) h₂ 2
  nlinarith [norm_pref_sq N 1 t]

theorem actual_tail {e : ℝ} (h : 108 ≤ m) (hb : 0 < b) (hba : b ≤ a) (ha : a < m)
    (r : Range m ((a:ℝ)/m) ((b:ℝ)/m) e)
    (p : Point m (variance m ((a:ℝ)/m) ((b:ℝ)/m)) u)
    (he : tilt (pool m a b) u = d) : Tail m (variance m ((a:ℝ)/m) ((b:ℝ)/m)) u (kernel m u d (H m a b)) := by
  have hm : 0 < m := by omega
  have hn : 0 < (m:ℝ) := by positivity
  have hM := pool_mix hb hba ha
  have hH : Models (H m a b) (pool m a b) := pool_models hb hba ha
  have hu := p.pos
  have hv := p.vp
  have h₀ (s : ℝ) (hs : s ∈ Set.Icc u 1) :
      (variance m ((a:ℝ)/m) ((b:ℝ)/m))/2*(s-u)^2 ≤
      (variance m ((a:ℝ)/m) ((b:ℝ)/m))/2 :=
    mul_le_of_le_one_right (by positivity)
      (by have := pow_le_pow_left₀ (sub_nonneg.mpr hs.1)
            (show s-u ≤ 1 by linarith [hs.2]) 2
          simpa using this)
  constructor
  · intro t ht
    have h₁ := (Complex.abs_re_le_norm _).trans (upper_kernel hm (by omega) hu hM hH he hu t
      (pref_short p.big hu.le p.u1 (by linarith [ht.1]) ht.2))
    rw [sub_self,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] at h₁
    rcases le_total 0.2 u with hu'|hu'
    · refine h₁.trans (le_trans ?_ (p.second_wide hu'))
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (by linarith [second_loss hm a b hu p.small.le ht.1 ht.2])) (by norm_num)
    rcases le_total 1.6 t with ht'|ht'
    · refine h₁.trans (le_trans ?_ p.second_close)
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (by linarith [second_thin hm a b hu hu' ht' ht.2])) (by norm_num)
    exact (narrow_loss p hM hH he ht.1 ht' hu').trans p.second_narrow
  · intro s hs
    have hsp := hu.trans_le hs.1
    have h₁ := upper_kernel hm (by omega) hu hM hH he hsp π
      (pref_short p.big hsp.le hs.2 Real.pi_pos.le le_rfl)
    refine h₁.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
    rcases le_total ((a:ℝ)/m*((b:ℝ)/m)) 0.6 with hz|hz
    · linarith [third_loss hm a b hsp hs.2,h₀ s hs,r.vhigh,mul_le_mul_of_nonneg_right hz hn.le]
    · linarith [third_boost h ha hba hz hsp hs.2,h₀ s hs,r.vupper]
  · intro t ht
    have hp : 0 ≤ t := by linarith [ht.1,Real.pi_pos]
    have h₁ := upper_kernel hm (by omega) hu hM hH he one_pos t
      (pref_middle p.big hp ht.2)
    refine h₁.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
    rw [loss,sum_sub_distrib]
    have htm : t ≤ π*m := ht.2.trans (by nlinarith [p.big,Real.pi_pos])
    linarith [denominator h ht.1 htm,numerator ha hba t,r.vhigh,h₀ 1 ⟨p.u1,le_rfl⟩]
  · intro t ht
    have h₁ := upper_kernel hm (by omega) hu hM hH he one_pos t
      (pref_long p.big zero_le_one le_rfl t)
    refine h₁.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
    rw [loss,sum_sub_distrib]
    have hp : π ≤ t := by linarith [ht.1,Real.pi_pos]
    obtain ⟨r',θ,k,Hs⟩ := sector_exists h hp ht.2
    have hr : 8 ≤ r' := by
      apply le_of_mul_le_mul_left _ Real.pi_pos
      linarith [ht.1,Hs.freq]
    linarith [denominator h hp ht.2,Hs.numerator_far ha hba hr,r.vhigh,h₀ 1 ⟨p.u1,le_rfl⟩]

end Narayana.Arc
