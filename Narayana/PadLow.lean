module

public import Narayana.Padding

@[expose] public section

noncomputable section
namespace Narayana.Start
open Finset Polynomial Check

variable {m a b n s t L : ℕ} {H : Poly}

theorem between_join (hs : s ≤ t) (ht : t ≤ L) :
    between s t * between t L = between s L := by
  apply mul_left_cancel₀ (fac_ne s)
  rw [← mul_assoc,between_fac hs,between_fac ht,between_fac (hs.trans ht)]

theorem extend_square (hs : n ≤ t+1) (hst : s ≤ t) (ht : t ≤ L) (p : Poly) :
    EqTo n ((between s L)^2 * p).coeff ((between s t)^2 * p).coeff := by
  have hh : (between s L)^2 * p =
      between t L * (between t L * ((between s t)^2 * p)) := by
    rw [← between_join hst ht]; ring
  rw [hh]
  exact (past_end hs L _).trans (past_end hs L _)

theorem padded_identity (hm : 108 ≤ m) (ha : 0 < a) (hb : 0 < b) (hbm : b ≤ m)
    (ha' : m+a+b ≤ L) (hm' : 2*m ≤ L) :
    group 1 107 * (between 108 m * (spare 109 (m+a) b L *
      (spare 109 (m+b) (m-b) L * (d 1 * P m a b)))) =
    between 109 L ^ 2 * G a b := by
  have hfac : d 1 * group 1 107 * between 108 m = fac m := by
    have hh : d 1 = fac 1 := by simp [fac]
    rw [hh,group_fac,show 1+107=108 by rfl,between_fac hm]
  have h₁ := spare_eq (show 109 ≤ m+a by omega) ha'
  have h₂ := spare_eq (show 109 ≤ m+b by omega) (show m+b+(m-b) ≤ L by omega)
  calc
    _ = (P m a b * (d 1 * group 1 107 * between 108 m)) *
        (spare 109 (m+a) b L * spare 109 (m+b) (m-b) L) := by ring
    _ = (spare 109 (m+a) b L * group (m+a) b) *
        (spare 109 (m+b) (m-b) L * group (m+b) (m-b)) * G a b := by
      rw [hfac,factors hbm]
      ring
    _ = _ := by rw [h₁,h₂,pow_two]

theorem lower_proof (hH : EqTo 1765 ((∏ j ∈ Icc 2 108, d j) * H).coeff
    ((∏ j ∈ Icc 110 1764, (d j)^2) : Poly).coeff)
    (h₀ : NN 1765 H) (h₁ : ∀ k, k < 1765 → k ≠ 1 → 0 < H.coeff k)
    (hm : 108 ≤ m) (ha : 0 < a) (hb : 0 < b) (hbm : b ≤ m) :
    Pos 1765 (d 1 * P m a b) := by
  let L := max 1764 (max (m+a+b) (2*m))
  have hL : 1764 ≤ L := le_max_left _ _
  have he := padded_identity hm ha hb hbm (L:=L) (by unfold L; omega) (by unfold L; omega)
  let Z := between 108 m * (spare 109 (m+a) b L *
      (spare 109 (m+b) (m-b) L * (d 1 * P m a b)))
  have hz : EqTo 1765 Z.coeff (G a b * H).coeff := by
    apply cancel_group (s:=1) (t:=107)
    unfold Z
    rw [he]
    refine (extend_square (t:=1764) (by decide) (by decide) hL _).trans ?_
    have hd : (∏ j ∈ Icc 2 108, d j) = group 1 107 := (between_icc 1 108).symm
    rw [hd,prod_pow,← between_icc 109 1764] at hH
    have hv := coeff_congr hH.symm (G a b)
    rwa [mul_comm (G a b) (_^2),mul_left_comm (G a b) (group 1 107)] at hv
  have hp : Pos 1765 Z := fun i hi => (hz i hi).symm ▸ (weighted ha hb h₀ h₁ i hi)
  exact undo_spare _ _ _ _ (undo_spare _ _ _ _ (undo_between _ _ hp))

end Narayana.Start
