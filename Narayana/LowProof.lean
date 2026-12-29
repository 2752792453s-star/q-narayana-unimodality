module

public import Narayana.Partitions

@[expose] public section

noncomputable section
namespace Narayana.Start
open Finset Polynomial Check

/-! Uniform lower bound at the start of the row, for unbounded m. -/
variable {m a b n : ℕ}

theorem first_G (ha : 0 < a) (hb : 0 < b) : (G a b).coeff 1 = 1 := by
  cases a with
  | zero => omega
  | succ a =>
    induction b with
    | zero => omega
    | succ b ih =>
      rw [G,coeff_add,coeff_X_pow_mul']
      cases b with
      | zero => simp [coeff_one,G_const]
      | succ b => simp [ih (Nat.succ_pos _)]

theorem weighted {p : Poly} (ha : 0 < a) (hb : 0 < b) (hp : NN n p)
    (h : ∀ k, k < n → k ≠ 1 → 0 < p.coeff k) : Pos n (G a b * p) := by
  intro k hk
  rw [coeff_mul]
  apply sum_pos'
  · intro x hx
    have := mem_antidiagonal.mp hx
    exact mul_nonneg (G_nonneg _ _ _) (hp _ (by omega))
  by_cases e : k=1
  · subst k
    refine ⟨(1,0),mem_antidiagonal.mpr rfl,?_⟩
    simp only [first_G ha hb,one_mul]
    exact h _ (by omega) (by decide)
  refine ⟨(0,k),mem_antidiagonal.mpr (zero_add k),?_⟩
  simpa [G_const] using h _ hk e

def group (b l : ℕ) := ∏ j ∈ range l, d (b+(j+1))

theorem group_fac (b l : ℕ) : fac b * group b l = fac (b+l) := by
  induction l with
  | zero => simp [group]
  | succ l ih =>
    unfold group at ih ⊢
    rw [prod_range_succ,← mul_assoc,ih,← Nat.add_assoc,fac_succ]

theorem factors (h : b ≤ m) :
    P m a b * fac m = group (m+a) b * (group (m+b) (m-b) * G a b) := by
  apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero (fac_ne a)
    (fac_ne b)) (fac_ne (m+a))) (fac_ne (m+b)))
  calc
    _ = P m a b * bot m a b := by unfold bot; ring
    _ = top m a b := P_spec m a b
    _ = (fac (m+b)*group (m+b) (m-b)) * (G a b * (fac a * fac b)) *
        (fac (m+a)*group (m+a) b) := by
      rw [group_fac,group_fac,G_fac,show m+b+(m-b)=2*m by omega]; rfl
    _ = _ := by ring

end Narayana.Start
