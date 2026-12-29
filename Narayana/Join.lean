module

public import Narayana.OuterRadius
public import Narayana.MiddleProof
public import Narayana.PadLow
public import Narayana.SmallProduct

@[expose] public section

noncomputable section
namespace Narayana.Wing
open Finset Real MeasureTheory Arc
open scoped Topology

/-! The central argument applies whenever the original saddle is
available, even if the coefficient is to the left of the old division point. -/
variable {m a b k : ℕ}

theorem Base.ambient (h : Base m a b) :
    Range m ((a:ℝ)/m) ((b:ℝ)/m) (1/(2*m)) := by
  have hn := h.mn
  have hab : (1:ℝ) ≤ (a:ℝ)*b := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.mul_pos (h.bp.trans_le h.ba) h.bp)
  refine ⟨h.mbig,by positivity,?_,by positivity,?_,?_,?_⟩
  · rw [div_le_iff₀ hn,one_mul]
    exact_mod_cast h.am.le
  · rw [div_le_iff₀ hn,one_mul]
    exact_mod_cast h.bm
  · field_simp; exact le_rfl
  · field_simp; linarith

theorem Base.central (h : Base m a b) (hk : 2*k ≤ D m a b)
    (he : offset m (D m a b) k < tilt (pool m a b) 0.86) :
    0 < delta (P m a b) k := by
  have r := h.ambient
  have hv := r.v18
  have hn := h.mn
  have hM := pool_mix h.bp h.ba h.am
  let d := offset m (D m a b) k
  have hd : 1 ≤ 2*(m:ℝ)*d := by
    have hx : 2*(k:ℝ) ≤ D m a b := by exact_mod_cast hk
    rw [show d=offset m (D m a b) k by rfl,offset,mul_div_cancel₀ _ (by positivity)]
    linarith
  have hd₀ : 0 < d := pos_of_mul_pos_right (by linarith : 0 < 2*(m:ℝ)*d) (by positivity)
  have hz : tilt (pool m a b) 0 < d := by rwa [tilt_zero hM]
  obtain ⟨u,hu,e⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 0.86)
    (tilt_cont hM (by linarith)) (show d ∈ Set.Icc _ _ from ⟨hz.le,he.le⟩)
  have hp := lt_of_le_of_ne hu.1 (by intro h'; rw [h',e] at hz; exact lt_irrefl _ hz)
  have hs := lt_of_le_of_ne hu.2 (by intro h'; rw [h'] at e; exact he.ne e.symm)
  have hb : variance m ((a:ℝ)/m) ((b:ℝ)/m) ≤ 0.67*m := by linarith [r.vupper]
  have hi : d ≤ 0.67*m*u := e ▸ (tilt_upper hM hp.le (by linarith)).trans
    (mul_le_mul_of_nonneg_right hb hp.le)
  have p : Point m (variance m ((a:ℝ)/m) ((b:ℝ)/m)) u :=
    ⟨h.mbig,hv,hb,hp,hs,by linarith [mul_le_mul_of_nonneg_left hi hn.le]⟩
  have ht := actual_tail h.big h.bp h.ba h.am r p e
  have hH : Models (H m a b) (pool m a b) := pool_models h.bp h.ba h.am
  have pos := contour_pos p hM hH e kernel_cont ht
  exact kernel_extract hn (center_axis _ _ _ u)
    (axis_pos (P_shape _ _ _) (by simp [P_const])) pos

theorem Base.split (h : Base m a b) (hk : 2*k ≤ D m a b) :
    0 < delta (P m a b) k ∨
    ∃ u M, Scale m a b u M ∧ radial m a b u = u*offset m (D m a b) k := by
  by_cases hl : k < 1765
  · obtain ⟨H,he,hn,hp⟩ := Start.small_product
    exact Or.inl (Start.lower_proof he hn hp h.big (h.bp.trans_le h.ba) h.bp h.bm _ hl)
  rcases lt_or_ge (offset m (D m a b) k) (tilt (pool m a b) 0.86) with he | he
  · exact Or.inl (h.central hk he)
  exact Or.inr (h.find_radius (by omega) he)

end Narayana.Wing
