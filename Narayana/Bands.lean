module

public import Narayana.Shoulder
public import Narayana.TailBudget

@[expose] public section

noncomputable section
namespace Narayana.Wing
open Finset Real MeasureTheory Arc
open scoped Topology

/-! Bounds on subintervals that may be clipped at either end.
The factor √W is included before the length estimate. -/

variable {m a b : ℕ} {u M W R K r l q z d C e i j s : ℝ}

def clip (l q t : ℝ) := min q (max l t)

theorem clip_left (hl : l ≤ q) : clip l q l = l := by simp [clip,hl]
theorem clip_right (_hl : l ≤ q) (hz : q ≤ z) : clip l q z = q := by
  exact min_eq_left (hz.trans (le_max_right _ _))

structure Bands (m a b : ℕ) (u M W R r K l q : ℝ) : Prop where
  cont : Continuous (pathValue m a b u M)
  index : r ≤ R
  pos : 0 < r
  scale : 0 < M
  root : √W ≤ K*R
  kn : 0 ≤ K
  lo : 0 ≤ l
  order : l ≤ q

theorem root_bound {c : ℝ} (hr : 0 < r) (hr' : r ≤ R) (hk : 0 ≤ K)
    (hw : W ≤ c*R) (hc : c ≤ K^2*r) : √W ≤ K*R := by
  have hR := hr.trans_le hr'
  rw [Real.sqrt_le_left (by positivity),mul_pow,pow_two R,← mul_assoc]
  exact hw.trans (mul_le_mul_of_nonneg_right
    (hc.trans (mul_le_mul_of_nonneg_left hr' (sq_nonneg K))) hR.le)

theorem lower_at (hM : 0 < M) (h : √W ≤ K*R) (_ht : 0 ≤ t) (hc : 0 ≤ C)
    (ha : 1+t^2 ≤ C^2) (he : d*R ≤ fall m a b u t) :
    -(K*R*C*Real.exp (-d*R)) ≤ √W*(pathValue m a b u M t).re := by
  have hn : ‖amp M t‖ ≤ C := le_of_sq_le_sq ((amp_sq hM t).trans ha) hc
  have hv : ‖pathValue m a b u M t‖ ≤ C*Real.exp (-d*R) := by
    rw [path_norm]
    exact mul_le_mul hn (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le hc
  have hx := mul_le_mul_of_nonneg_right h (mul_nonneg hc (Real.exp_pos (-d*R)).le)
  linarith [mul_le_mul_of_nonneg_left (low_by_norm hv) (Real.sqrt_nonneg W)]

variable (h : Bands m a b u M W R r K l q)
include h

theorem Bands.piece (hij : i ≤ j) (hc : 0 ≤ C) (ha : 1+j^2 ≤ C^2)
    (hd : 1 ≤ d*r) (hm : Real.exp (-d*r) ≤ s) (hh : (j-i)*K*C*r*s ≤ e)
    (he : ∀ t, l ≤ t → t ≤ q → i ≤ t → t ≤ j → d*R ≤ fall m a b u t) :
    -e ≤ area (pathValue m a b u M) W (clip l q i) (clip l q j) := by
  have hr := h.pos
  have hk := h.kn
  have hR := hr.trans_le h.index
  have hw := sub_nonneg.mpr hij
  have hs := (Real.exp_pos _).le.trans hm
  have order : clip l q i ≤ clip l q j := min_le_min le_rfl (max_le_max le_rfl hij)
  have he₀ : 0 ≤ e := le_trans (by positivity) hh
  rcases order.eq_or_lt with h₀|h₀
  · rw [h₀]; simpa [area] using he₀
  have hi : i ≤ clip l q i := by
    have hu : clip l q i < q := h₀.trans_le (min_le_left _ _)
    unfold clip at *
    have h' := (min_lt_iff.mp hu).resolve_left (lt_irrefl _)
    exact le_min ((le_max_right _ _).trans h'.le) (le_max_right _ _)
  have hj : clip l q j ≤ j := by
    have hl : l < clip l q j := lt_of_le_of_lt (le_min h.order (le_max_left _ _)) h₀
    have hz : l < j := lt_of_not_ge fun h' => (not_le_of_gt hl)
      ((min_le_right _ _).trans (max_le le_rfl h'))
    exact (min_le_right _ _).trans (max_le hz.le le_rfl)
  have h₁ : (clip l q j - clip l q i) * (-(K*R*C*Real.exp (-d*R))) ≤
      area (pathValue m a b u M) W (clip l q i) (clip l q j) := by
    apply area_lb h.cont W order
    intro t ht
    have h₁ : l ≤ t := le_trans (le_min h.order (le_max_left _ _)) ht.1
    have h₂ : t ≤ q := ht.2.trans (min_le_left _ _)
    have h₃ := h.lo.trans h₁
    have h₄ := ht.2.trans hj
    exact lower_at h.scale h.root h₃ hc ((add_le_add_right
      (pow_le_pow_left₀ h₃ h₄ 2) _).trans ha) (he t h₁ h₂ (hi.trans ht.1) h₄)
  have h₂ : R * Real.exp (-d*R) ≤ r*s := by
    simpa using (decay 1 (c:=d) (by decide) hr h.index (by simpa using hd)).trans
      (mul_le_mul_of_nonneg_left hm (pow_nonneg hr.le _))
  have h₃ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ (j-i)*K*C by positivity)
  have h₄ := mul_le_mul_of_nonneg_right (sub_le_sub hj hi)
    (show 0 ≤ K*R*C*Real.exp (-d*R) by positivity)
  linarith

theorem Bands.outer (hc : 0 ≤ C) (ha : 1+q ≤ C*R)
    (hd : 3 ≤ d*r) (hm : Real.exp (-d*r) ≤ s) (hh : K*C^2*r^3*s ≤ e)
    (he : ∀ t, l ≤ t → t ≤ q → d*R ≤ fall m a b u t) :
    -e ≤ area (pathValue m a b u M) W l q := by
  have hr := h.pos
  have hk := h.kn
  have hR := hr.trans_le h.index
  have h₁ : (q-l) * (-(K*R*(C*R)*Real.exp (-d*R))) ≤ area (pathValue m a b u M) W l q := by
    apply area_lb h.cont W h.order
    intro t ht
    have h₀ := h.lo.trans ht.1
    refine lower_at h.scale h.root h₀ (by positivity) ?_ (he t ht.1 ht.2)
    have hs := pow_le_pow_left₀ (show 0 ≤ 1+t by positivity) (show 1+t ≤ C*R by linarith [ht.2]) 2
    linarith
  have h₂ := (decay 3 (c:=d) (by decide) hr h.index (by simpa using hd)).trans
    (mul_le_mul_of_nonneg_left hm (pow_nonneg hr.le _))
  have h₃ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ K*C^2 by positivity)
  have h₄ := mul_le_mul_of_nonneg_right (show q-l ≤ C*R by linarith [h.lo])
    (show 0 ≤ K*R*(C*R)*Real.exp (-d*R) by positivity)
  linarith

end Narayana.Wing
