module

public import Narayana.Slices

@[expose] public section

noncomputable section
namespace Narayana.Arc
open Finset Real MeasureTheory
open scoped Topology

/-! Ordered linearity on continuous integrands supported on the window.
We will use only the mass and a first-moment bound. -/

abbrev Average := (ℝ → ℝ) → ℝ

structure Mix (M : Average) (v : ℝ) : Prop where
  const : ∀ c, M (fun _ => c) = v/2*c
  mom : M (fun z => z) ≤ v/24
  scale : ∀ c f, M (fun z => c * f z) = c * M f
  add : ∀ {f g}, ContinuousOn f window → ContinuousOn g window →
    M (fun z => f z + g z) = M f + M g
  sub : ∀ {f g}, ContinuousOn f window → ContinuousOn g window →
    M (fun z => f z - g z) = M f - M g
  mono : ∀ {f g}, ContinuousOn f window → ContinuousOn g window →
    (∀ z ∈ window, f z ≤ g z) → M f ≤ M g

def pool (m a b : ℕ) : Average := fun f =>
  ∑ i ∈ keys m b, accum (leftEnd m i) (rightEnd m a b i) f

theorem rod_band {m a b : ℕ} (hb : 0 < b) (hba : b ≤ a) (ha : a < m) {i : ℕ ⊕ ℕ}
    (hi : i ∈ keys m b) : Band (leftEnd m i) (rightEnd m a b i) := by
  obtain ⟨hp,hs,hl,hu⟩ := ends hb hba ha hi
  exact ⟨hp,hl,hs,hu⟩

theorem pool_mix {m a b : ℕ} (hb : 0 < b) (hba : b ≤ a) (ha : a < m) :
    Mix (pool m a b) (variance m ((a:ℝ)/m) ((b:ℝ)/m)) := by
  rw [← variance_eq (by omega : 0 < m) (by omega : b ≤ m)]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro c
    simp only [pool,accum_const,← Finset.sum_mul,← Finset.sum_div]
    ring
  · unfold pool
    have h := Finset.sum_le_sum (s:=keys m b) fun i hi => (rod_band hb hba ha hi).moment
    rw [← Finset.sum_div] at h
    exact h.trans (by apply le_of_eq; ring)
  · intro c f
    simp only [pool,accum_scale,Finset.mul_sum]
  · intro f g hf hg
    rw [pool,pool,pool,← sum_add_distrib]
    exact sum_congr rfl fun i hi => (rod_band hb hba ha hi).add hf hg
  · intro f g hf hg
    rw [pool,pool,pool,← sum_sub_distrib]
    exact sum_congr rfl fun i hi => (rod_band hb hba ha hi).sub hf hg
  · intro f g hf hg he
    exact sum_le_sum fun i hi => (rod_band hb hba ha hi).mono hf hg he

variable {v : ℝ} {M : Average} {f : ℝ → ℝ} (h : Mix M v)
include h

theorem Mix.above (hf : ContinuousOn f window) {a b : ℝ} (hb : 0 ≤ b)
    (he : ∀ z ∈ window, f z ≤ a + b*z) : M f ≤ v/2*a + b*(v/24) := by
  have hh := h.mono hf (continuousOn_const.fun_add (continuousOn_const.fun_mul continuousOn_id)) he
  rw [h.add continuousOn_const (continuousOn_const.fun_mul continuousOn_id),h.const,
    h.scale b id] at hh
  exact hh.trans (by gcongr; exact h.mom)

theorem Mix.below (hf : ContinuousOn f window) {a b : ℝ} (hb : 0 ≤ b)
    (he : ∀ z ∈ window, a - b*z ≤ f z) : v/2*a - b*(v/24) ≤ M f := by
  have hh := h.mono (continuousOn_const.fun_sub (continuousOn_const.fun_mul continuousOn_id)) hf he
  rw [h.sub continuousOn_const (continuousOn_const.fun_mul continuousOn_id),h.const,
    h.scale b id] at hh
  exact le_trans (by gcongr; exact h.mom) hh

theorem Mix.upper (hf : ContinuousOn f window) {a : ℝ}
    (he : ∀ z ∈ window, f z ≤ a) : M f ≤ v/2*a :=
  (h.mono hf continuousOn_const he).trans_eq (h.const _)

theorem Mix.lower (hf : ContinuousOn f window) {a : ℝ}
    (he : ∀ z ∈ window, a ≤ f z) : v/2*a ≤ M f :=
  (h.const a).symm.trans_le (h.mono continuousOn_const hf he)

end Narayana.Arc
