module

public import Narayana.LogKernel

@[expose] public section

noncomputable section
namespace Narayana.Arc
open Finset Real MeasureTheory
open scoped Topology

/-! Existence of a radius. Divided differences replace differentiation
under an infinite integral. -/

def slope (u z : ℝ) := 2*u/(1+z*u^2)^2
def tilt (M : Average) (u : ℝ) := M (slope u)
def axisLog (u z : ℝ) := u^2 / (1+z*u^2)

theorem cSlope (u : ℝ) : ContinuousOn (slope u) window := by
  unfold slope
  refine continuousOn_const.div (by fun_prop) ?_
  intro z hz
  have := hz.1
  positivity

theorem cAxis (u : ℝ) : ContinuousOn (axisLog u) window := by
  unfold axisLog
  refine continuousOn_const.div (by fun_prop) ?_
  intro z hz
  have := hz.1
  positivity

theorem slope_sub {u s z : ℝ} (hu : 0 ≤ u) (hs : u ≤ s) (hs' : s ≤ 1) (hz : z ∈ window) :
    0 ≤ slope s z - slope u z ∧ slope s z - slope u z ≤ 2*(s-u) := by
  have z0 := hz.1
  have z1 := hz.2
  have s0 := hu.trans hs
  have u1 := hs.trans hs'
  let K := 1-2*s*u*z-s*u*z^2*(s^2+s*u+u^2)
  have hK : 0 ≤ K ∧ K ≤ 1 := by
    have b₁ : 2*s*u*z ≤ 2*1*1*0.23 := by gcongr
    have b₂ : s*u*z^2*(s^2+s*u+u^2) ≤
        1*1*0.23^2*((1:ℝ)^2+1*1+1^2) := by gcongr
    unfold K
    exact ⟨by linarith,by linarith [show 0 ≤ 2*s*u*z by positivity,
      show 0 ≤ s*u*z^2*(s^2+s*u+u^2) by positivity]⟩
  have hden : 1 ≤ (1+z*s^2)^2*(1+z*u^2)^2 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))
      (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))
  have e : slope s z - slope u z = 2*(s-u) *
      (K/((1+z*s^2)^2*(1+z*u^2)^2)) := by
    unfold slope K
    field_simp
    ring
  rw [e]
  have hsu := sub_nonneg.mpr hs
  exact ⟨mul_nonneg (by positivity) (div_nonneg hK.1 (by positivity)),
    mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr (hK.2.trans hden))⟩

variable {M : Average} {v : ℝ} (h : Mix M v)
include h

theorem tilt_sub {u s : ℝ} (hu : 0 ≤ u) (hs : u ≤ s) (hs' : s ≤ 1) :
    0 ≤ tilt M s - tilt M u ∧ tilt M s - tilt M u ≤ v*(s-u) := by
  unfold tilt
  rw [← h.sub (cSlope s) (cSlope u)]
  have hc := (cSlope s).fun_sub (cSlope u)
  have hlo := h.lower hc (fun z hz => (slope_sub hu hs hs' hz).1)
  have hhi := h.upper hc (fun z hz => (slope_sub hu hs hs' hz).2)
  constructor <;> linarith

theorem tilt_zero : tilt M 0 = 0 := by
  simp [tilt,show slope 0=(fun _ => 0) by funext z; simp [slope],h.const]

theorem tilt_cont (hv : 0 < v) : ContinuousOn (tilt M) (Set.Icc 0 0.86) := by
  rw [Metric.continuousOn_iff]
  intro u hu ε hε
  refine ⟨ε/v,by positivity,?_⟩
  intro s hs hd
  rw [Real.dist_eq,lt_div_iff₀ hv] at hd
  rw [Real.dist_eq]
  rcases le_total u s with h'|h'
  · obtain ⟨h₀,h₁⟩ := tilt_sub h hu.1 h' (le_trans hs.2 (by norm_num))
    rw [abs_of_nonneg (sub_nonneg.mpr h')] at hd
    rw [abs_of_nonneg h₀]
    linarith
  · obtain ⟨h₀,h₁⟩ := tilt_sub h hs.1 h' (le_trans hu.2 (by norm_num))
    rw [abs_of_nonpos (sub_nonpos.mpr h')] at hd
    rw [abs_of_nonpos (by linarith)]
    linarith

theorem tilt_lower {u : ℝ} (hu : 0 ≤ u) : v*u*(1-u^2/6) ≤ tilt M u := by
  have e : ∀ z ∈ window, 2*u-4*u^3*z ≤ slope u z := by
    intro z hz
    have := hz.1
    rw [slope,le_div_iff₀ (by positivity)]
    have h₁ : 0 ≤ u^5*z^2 := by positivity
    have h₂ : 0 ≤ u^7*z^3 := by positivity
    linarith
  exact le_trans (by apply le_of_eq; ring) (h.below (cSlope u) (by positivity) e)

theorem tilt_upper {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) : tilt M u ≤ v*u := by
  have hl := (tilt_sub h le_rfl hu hu').2
  rwa [tilt_zero h,sub_zero,sub_zero] at hl

theorem hit_saddle (hv : 0 < v) {d : ℝ} (hd : 0 < d) (hd' : d ≤ 0.75*v) :
    ∃ u : ℝ, 0 < u ∧ u < 0.86 ∧ tilt M u = d := by
  have h₀ : tilt M 0 < d := by rwa [tilt_zero h]
  have h₁ : d < tilt M 0.86 := by linarith [tilt_lower h (u:=0.86) (by norm_num)]
  obtain ⟨u,hu,he⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 0.86)
    (tilt_cont h hv) (show d ∈ Set.Icc _ _ from ⟨h₀.le,h₁.le⟩)
  refine ⟨u,lt_of_le_of_ne hu.1 ?_,lt_of_le_of_ne hu.2 ?_,he⟩
  · intro h'; rw [h',he] at h₀; exact lt_irrefl _ h₀
  · intro h'; rw [h'] at he; exact h₁.ne he.symm

omit h in
structure Point (N v u : ℝ) : Prop where
  big : 108 ≤ N
  vmin : 18 ≤ v
  vmax : v ≤ 0.67*N
  pos : 0 < u
  small : u < 0.86
  inv : 1 ≤ 1.34*N^2*u

omit h in
theorem saddle {N A B d : ℝ} (r : Range N A B d) (hm : Mix M (variance N A B)) :
    ∃ u : ℝ, Point N (variance N A B) u ∧ tilt M u = d := by
  obtain ⟨u,hu,hu',e⟩ := hit_saddle hm (by linarith [r.v18]) r.dpos r.vsaddle
  have hv : variance N A B ≤ 0.67*N := by linarith [r.vupper,r.big]
  have hd : d ≤ 0.67*N*u := e ▸ (tilt_upper hm hu.le (by linarith)).trans
    (mul_le_mul_of_nonneg_right hv hu.le)
  exact ⟨u,⟨r.big,r.v18,hv,hu,hu',by linarith [mul_le_mul_of_nonneg_left hd r.Npos.le,r.near]⟩,e⟩

end Narayana.Arc
