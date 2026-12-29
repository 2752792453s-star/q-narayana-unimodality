module

public import Narayana.Vandermonde
public import Narayana.Symmetry

@[expose] public section

/-! A second Vandermonde identity. Summing the shifted Narayana polynomials
gives the super Catalan polynomial. The two identities together allow a
well-founded proof of polynomiality with nonnegative integral coefficients. -/
noncomputable section
namespace Narayana
open Polynomial Finset

def chooseQ (a j : ℕ) : Poly := if j ≤ a then G j (a-j) else 0

theorem chooseQ_step (a j : ℕ) :
    chooseQ (a+1) (j+1) = chooseQ a (j+1) + X^(a-j) * chooseQ a j := by
  unfold chooseQ
  by_cases hj : j < a
  · obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le (show j+1 ≤ a by omega)
    rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega),
        show a+1-(j+1)=t+1 by omega,show a-(j+1)=t by omega,show a-j=t+1 by omega,G]
  by_cases he : j=a
  · subst j; simp
  rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),mul_zero,add_zero]

def splitTerm (A m k j : ℕ) : Poly :=
  X^(J m j) * chooseQ A j * G (k-j) (m+j)

theorem split_step (A m k j : ℕ) :
    splitTerm (A+1) m (k+1) (j+1) = splitTerm A m (k+1) (j+1) +
      X^(m+A+1) * splitTerm A (m+1) k j := by
  unfold splitTerm
  rw [chooseQ_step,Nat.succ_sub_succ_eq_sub,show m+(j+1)=m+1+j by omega]
  by_cases hj : j ≤ A
  · have eq : J m (j+1)+(A-j)=m+A+1+J (m+1) j := by
      obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hj
      rw [Nat.add_sub_cancel_left]; unfold J; ring
    rw [mul_add,add_mul,← mul_assoc,← pow_add,eq,pow_add]
    ring
  have h : chooseQ A j = 0 := ite_eq_right hj
  rw [h]; ring

theorem split_vandermonde (A m k : ℕ) :
    ∑ j ∈ range (k+1), splitTerm A m k j = G k (m+A) := by
  induction A generalizing m k with
  | zero =>
    rw [sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
    · simp [splitTerm,J,chooseQ]
    · intro i _ hi; simp [splitTerm, chooseQ,hi]
  | succ A ih =>
    cases k with
    | zero => simp [splitTerm,chooseQ,J]
    | succ k =>
      have e : splitTerm (A+1) m (k+1) 0 = splitTerm A m (k+1) 0 := by
        simp [splitTerm,chooseQ]
      calc
        _ = (∑ j ∈ range (k+1+1), splitTerm A m (k+1) j) +
            X^(m+A+1) * ∑ j ∈ range (k+1), splitTerm A (m+1) k j := by
          rw [sum_range_succ' _ (k+1),sum_range_succ' (splitTerm A m (k+1)) (k+1),e]
          simp_rw [split_step]
          rw [sum_add_distrib,← Finset.mul_sum]
          ring
        _ = _ := by
          rw [ih,ih,show m+1+A=m+A+1 by omega,← Nat.add_assoc m A 1,show G (k+1) (m+A+1) = G (k+1) (m+A)+X^(m+A+1)*G k (m+A+1) by rw [G]]

def superSum (m k : ℕ) (P : ℕ → Poly) := ∑ j ∈ range (k+1), (X : Poly)^(J m j) * P j

theorem superSum_identity (m k : ℕ) (P : ℕ → Poly)
    (h : ∀ j, j ≤ k → Spec m j (k-j) (P j)) :
    superSum m k P * G m k = G m m * G k (m+(m+k)) := by
  rw [← split_vandermonde,superSum,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  have e := (h j (by omega)).eq87
  rw [Nat.add_sub_of_le (by omega : j ≤ k)] at e
  rw [mul_assoc,e,splitTerm,chooseQ,ite_eq_left (by omega),show m+k-j=m+(k-j) by omega]
  ring

theorem superSum_spec (m k : ℕ) (P : ℕ → Poly)
    (h : ∀ j, j ≤ k → Spec m j (k-j) (P j)) :
    SuperSpec m (m+k) (superSum m k P) := by
  have e := superSum_identity m k P h
  unfold SuperSpec
  calc
    _ = (superSum m k P * G m k) *
      ((fac m * fac m) * (fac k * fac (m+(m+k)))) := by
        rw [← G_fac m k]
        ring
    _ = (G m m * (fac m * fac m)) *
        (G k (m+(m+k)) * (fac k * fac (m+(m+k)))) := by rw [e]; ring
    _ = _ := by
      rw [G_fac,G_fac,two_mul,show k+(m+(m+k))=2*(m+k) by omega]

end Narayana
