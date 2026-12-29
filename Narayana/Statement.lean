module

public import Narayana.Result

@[expose] public section

/-!
# Cross-checks in the notation of the question
The first statement uses only the q-factorials in the manuscript,
with each [s] equal to 1 + ... + X^(s-1). The second describes the
whole set of degrees of maximum coefficient.
-/
noncomputable section
namespace Narayana
open Polynomial

theorem qFact_ne (n : ℕ) : qFact n ≠ 0 := by
  intro h
  have he := fac_eq n
  rw [h,mul_zero] at he
  exact fac_ne n he

def Equation (m a b : ℕ) (p : Poly) :=
  p * (qFact m * qFact a * qFact b * qFact (m+a) * qFact (m+b)) =
    qFact (2*m) * qFact (a+b) * qFact (m+a+b)

theorem original_equation (m a b : ℕ) (p : Poly) :
    Original (m+a+b) m a p ↔ Equation m a b p := by
  rw [original_iff,Spec,bot,top,Equation]
  have he : 2*m+(a+b)+(m+a+b)=m+a+b+(m+a)+(m+b) := by omega
  let r := d 1 ^ (2*m+(a+b)+(m+a+b))
  have hr : r ≠ 0 := pow_ne_zero _ (d_ne (by decide : 0<1))
  have h₁ :
      p * (fac m * fac a * fac b * fac (m+a) * fac (m+b)) =
      r * (p * (qFact m * qFact a * qFact b * qFact (m+a) * qFact (m+b))) := by
    unfold r
    rw [he]
    simp only [fac_eq,pow_add]
    ring
  have h₂ :
      fac (2*m) * fac (a+b) * fac (m+a+b) =
      r * (qFact (2*m) * qFact (a+b) * qFact (m+a+b)) := by
    unfold r
    simp only [fac_eq,pow_add]
    ring
  rw [h₁,h₂]
  exact ⟨mul_left_cancel₀ hr, congrArg (r * ·)⟩

def FactorialStatement : Prop := ∀ (m a b : ℕ),
  ∃ p : ℤ[X],
    p * (qFact m * qFact a * qFact b * qFact (m+a) * qFact (m+b)) =
      qFact (2*m) * qFact (a+b) * qFact (m+a+b) ∧
    (∀ q : ℤ[X], Equation m a b q → q = p) ∧
    p.natDegree = m*m+2*a*b ∧
    (∀ i j : ℕ, i+j = p.natDegree → p.coeff i = p.coeff j) ∧
    (∀ i : ℕ, i ≤ p.natDegree → 0 < p.coeff i) ∧
    (∀ i j : ℕ, i ≤ j → 2*j ≤ p.natDegree → p.coeff i ≤ p.coeff j) ∧
    (∀ i j : ℕ, i ≤ j → p.natDegree ≤ 2*i → p.coeff j ≤ p.coeff i)

theorem factorial_form (h : Conjecture1) : FactorialStatement := by
  intro m a b
  have hm : m ≤ m+a+b := by omega
  have ha : a ≤ m+a+b-m := by omega
  obtain ⟨p,hp,hu,_,hl,hr⟩ := h (m+a+b) m a hm ha
  have ht := degree_and_mirror hm ha hp
  have hd : p.natDegree = m*m+2*a*b := by
    rw [ht.1,show m+a+b-m-a = b by omega]
  have hc : p.coeff 0 = 1 := by rw [original_identify hm ha hp, P_const]
  refine ⟨p,(original_equation m a b p).mp hp,fun q hq =>
    hu _ ((original_equation _ _ _ _).mpr hq),hd,ht.2,?_,?_,?_⟩
  · intro i hi
    have first (k : ℕ) (hk : k ≤ p.natDegree/2) : 0 < p.coeff k :=
      lt_of_lt_of_le (by omega : 0 < p.coeff 0)
        (hl (Set.mem_Iic.mpr (by omega)) (Set.mem_Iic.mpr hk) (by omega))
    by_cases he : i ≤ p.natDegree/2
    · exact first i he
    rw [ht.2 i (p.natDegree-i) (by omega)]
    exact first _ (by omega)
  · intro i j hij hj
    exact hl (Set.mem_Iic.mpr (by omega)) (Set.mem_Iic.mpr (by omega)) hij
  intro i j hij hi
  exact hr (Set.mem_Ici.mpr (by omega)) (Set.mem_Ici.mpr (by omega)) hij

end Narayana
