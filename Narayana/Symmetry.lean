module

public import Narayana.Shape

@[expose] public section

/-! Symmetry of the original polynomial follows from (87) by cancellation,
not from the second expansion, whose centers differ. -/
noncomputable section
namespace Narayana
open Polynomial Finset

variable {p q : Poly} {N M : ℕ}

theorem mul_coeff_zero (p q : Poly) :
    (p*q).coeff 0 = p.coeff 0 * q.coeff 0 := by
  simp [coeff_mul]

theorem G_const (a b : ℕ) : (G a b).coeff 0 = 1 := by
  induction b with
  | zero => simp
  | succ b ih =>
    cases a with
    | zero => simp
    | succ a => rw [G, coeff_add, ih, coeff_X_pow_mul', ite_eq_right (by omega), add_zero]

theorem Shape.exact_degree (h : Shape p N) (h0 : p.coeff 0 ≠ 0) : p.natDegree = N := by
  apply le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr h.bound)
  exact le_natDegree_of_ne_zero (by rw [h.mirror N 0 (by omega)]; exact h0)

theorem shape_of_product (hq : Shape q M) (hc : q.coeff 0 = 1) (h : Shape (p*q) (N+M))
    (hn : ∀ i, 0 ≤ p.coeff i) : Shape p N := by
  have hq0 : q ≠ 0 := by intro he; simp [he] at hc
  have hd : p.natDegree ≤ N := by
    by_cases hp : p = 0
    · simp [hp]
    have e := natDegree_le_iff_coeff_eq_zero.mpr h.bound
    rw [natDegree_mul hp hq0, hq.exact_degree (by omega)] at e
    omega
  have e := h.reflection
  rw [reflect_mul p q hd (natDegree_le_iff_coeff_eq_zero.mpr hq.bound), hq.reflection] at e
  have eq := mul_right_cancel₀ hq0 e
  refine ⟨natDegree_le_iff_coeff_eq_zero.mp hd,?_,hn⟩
  intro i j hi
  have t : (reflect N p).coeff j = p.coeff j := by rw [eq]
  rw [coeff_reflect,revAt_le (by omega : j≤N),show N-j=i by omega] at t
  exact t

theorem G_shape (a b : ℕ) : Shape (G a b) (a*b) := by
  induction a generalizing b with
  | zero => simpa using one_hill.toShape
  | succ a ia =>
    induction b with
    | zero => simpa using one_hill.toShape
    | succ b ib =>
      have h₁ := ia (b+1)
      have h₂ := ib
      have other : G (a+1) (b+1) = G a (b+1) + X^(a+1) * G (a+1) b := by
        rw [G_symm, G, G_symm (b+1) a, G_symm b (a+1)]
      have e₁ : (a+1)*(b+1)=a*(b+1)+(b+1) := by ring
      have e₂ : (a+1)*(b+1)=(a+1)*b+(a+1) := by ring
      constructor
      · intro i hi
        rw [G,coeff_add, coeff_X_pow_mul',h₂.bound i (by omega), ite_eq_left (by omega),
          h₁.bound _ (by omega), add_zero]
      · intro i j hij
        conv_lhs => rw [G,coeff_add,coeff_X_pow_mul']
        conv_rhs => rw [other,coeff_add,coeff_X_pow_mul']
        have t₁ : (G (a+1) b).coeff i =
            if a+1 ≤ j then (G (a+1) b).coeff (j-(a+1)) else 0 := by
          split
          · exact h₂.mirror _ _ (by omega)
          · exact h₂.bound _ (by omega)
        have t₂ : (G a (b+1)).coeff j =
            if b+1 ≤ i then (G a (b+1)).coeff (i-(b+1)) else 0 := by
          split
          · exact h₁.mirror _ _ (by omega)
          · exact h₁.bound _ (by omega)
        rw [t₁,t₂,add_comm]
      · intro i
        rw [G,coeff_add,coeff_X_pow_mul']
        refine add_nonneg (h₂.nn _) ?_
        split <;> [exact h₁.nn _; omega]

theorem Spec.eq87 {m a b : ℕ} (h : Spec m a b p) :
    p * G m (a+b) = G m m * G a (m+b) * G b (m+a) := by
  have e := (original_iff m a b p).mpr h
  unfold Original at e
  rw [show m+a+b-m=a+b by omega,show m+a+b-a=m+b by omega,
      show m+a+b-(a+m)=b by omega, Nat.add_comm a m,G_symm (m+a) b] at e
  exact e

theorem Spec.constant {m a b : ℕ} (h : Spec m a b p) : p.coeff 0 = 1 := by
  have e := congrArg (fun r : Poly => r.coeff 0) h.eq87
  simpa only [mul_coeff_zero,G_const,mul_one] using e

theorem Spec.shape {m a b : ℕ} (h : Spec m a b p) (hn : ∀ i, 0 ≤ p.coeff i) :
    Shape p (D m a b) := by
  apply shape_of_product (G_shape m (a+b)) (G_const m (a+b)) _ hn
  rw [h.eq87,show D m a b + m*(a+b) = m*m+a*(m+b)+b*(m+a) by unfold D; ring]
  exact ((G_shape m m).mul (G_shape a (m+b))).mul (G_shape b (m+a))

end Narayana
