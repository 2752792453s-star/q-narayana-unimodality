module

public import Narayana.Result

@[expose] public section

noncomputable section
namespace Narayana
open Polynomial

/-! A precise classification of the degrees attaining the maximum. -/

def PeakStatement : Prop := ∀ (n m k : ℕ) (p : Poly), m ≤ n → k < n-m →
    0 < m → 0 < k → Original n m k p → ∀ i : ℕ,
    (∀ j : ℕ, p.coeff j ≤ p.coeff i) ↔
    if n = 5 ∧ m = 3 ∧ k = 1
    then 4 ≤ i ∧ i ≤ 7
    else i = p.natDegree/2 ∨ i = (p.natDegree+1)/2

theorem peak_positions_of (h : Conjecture1) (hs : StrictStatement) : PeakStatement := by
  intro n m k p hm hk hm' hk' hp
  obtain ⟨q,_,hu,_,hl,hr⟩ := h n m k hm hk.le
  have hq := hu p hp
  subst q
  obtain ⟨hd,hsym⟩ := degree_and_mirror hm hk.le hp
  have hi := hs n m k p hm hk hm' hk' hp
  have hc : p.coeff 0 = 1 := by rw [original_identify hm hk.le hp,P_const]
  have hmax (t : ℕ) : p.coeff t ≤ p.coeff (p.natDegree/2) := by
    rcases le_total t (p.natDegree/2) with ht|ht
    · exact hl (Set.mem_Iic.mpr ht) (Set.mem_Iic.mpr le_rfl) ht
    exact hr (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  have he : n = 5 ∧ m = 3 ∧ k = 1 → p.natDegree = 11 := by
    rintro ⟨hn,hm,hk⟩
    rw [hd,hn,hm,hk]
  intro i
  constructor
  · intro htop
    have hdeg : i ≤ p.natDegree := by
      by_contra! hbad
      have := htop 0
      rw [hc,coeff_eq_zero_of_natDegree_lt hbad] at this
      omega
    have before (r : ℕ) (hri : p.coeff r = p.coeff i) (hr : r+1 ≤ p.natDegree/2) :
        n = 5 ∧ m = 3 ∧ k = 1 ∧ r = 4 := by
      by_contra hn
      have hx := hi r hr
      rw [ite_eq_right hn] at hx
      exact (not_lt.mpr (htop (r+1))) (hri ▸ hx)
    have hL := before i rfl
    have hR := before (p.natDegree-i) (hsym _ _ (by omega))
    split
    · rename_i e
      have := he e
      omega
    omega
  intro hpos j
  suffices p.coeff (p.natDegree/2) = p.coeff i by rw [← this]; exact hmax _
  split at hpos
  · rename_i e
    have dd := he e
    have hx := hi 4 (by omega)
    rw [ite_eq_left ⟨e.1,e.2.1,e.2.2,rfl⟩] at hx
    rw [show p.natDegree/2 = 5 by omega]
    have hx₆ := hsym 5 6 (by omega)
    have hx₇ := (hx.symm.trans (hsym 4 7 (by omega)))
    rcases (show i=4 ∨ i=5 ∨ i=6 ∨ i=7 by omega) with rfl|rfl|rfl|rfl
    · exact hx.symm
    · rfl
    · exact hx₆
    exact hx₇
  rcases hpos with rfl|rfl
  · rfl
  exact hsym _ _ (by omega)

end Narayana
