module

public import Narayana.Word
public import Narayana.Existence

@[expose] public section

noncomputable section
namespace Narayana.Word
open Polynomial Finset

/-! One radix works throughout a row. We cancel all factors of 1-X
before evaluating at 1, both for the mass and for its monotonicity. -/

private theorem fact_ne (n : ℕ) : fact n ≠ 0 := by
  induction n with
  | zero => simp [fact]
  | succ n ih => rw [fact]; exact mul_ne_zero (Nat.succ_ne_zero _) ih

private theorem qInt_one (n : ℕ) : (qInt n).eval 1 = (n:ℤ) := by
  simp [qInt, eval_finsetSum]

private theorem qFact_one (n : ℕ) : (qFact n).eval 1 = (fact n:ℤ) := by
  induction n with
  | zero => simp [qFact, fact]
  | succ n ih => rw [qFact, eval_mul, ih, qInt_one, fact, Nat.cast_mul, mul_comm]

private theorem normalized (m a b : ℕ) :
    P m a b * (qFact m * qFact a * qFact b * qFact (m+a) * qFact (m+b)) =
      qFact (2*m) * qFact (a+b) * qFact (m+a+b) := by
  apply mul_left_cancel₀ (pow_ne_zero (m+a+b+(m+a)+(m+b)) (d_ne (by decide : 0 < 1)))
  calc
    _ = P m a b * bot m a b := by simp only [bot, fac_eq, pow_add]; ring
    _ = top m a b := P_spec m a b
    _ = _ := by
      rw [show m+a+b+(m+a)+(m+b) = 2*m+(a+b)+(m+a+b) by omega]
      simp only [top, fac_eq, pow_add]
      ring

theorem eval_nonneg (m a b : ℕ) {x : ℤ} (hx : 0 ≤ x) :
    0 ≤ (P m a b).eval x := by
  rw [eval_eq_sum_range]
  exact sum_nonneg fun i _ => mul_nonneg ((P_shape _ _ _).nn i) (pow_nonneg hx _)

theorem mass_eval (m a b : ℕ) : (mass m a b : ℤ) = (P m a b).eval 1 := by
  have e := congrArg (fun p : Poly => p.eval 1) (normalized m a b)
  simp only [eval_mul, qFact_one] at e
  have h := eval_nonneg m a b (by decide : (0:ℤ) ≤ 1)
  rw [← Int.toNat_of_nonneg h, Int.ofNat_inj]
  symm
  unfold mass
  apply Nat.eq_div_of_mul_eq_left
  · repeat' first | apply mul_ne_zero | exact fact_ne _
  apply Int.ofNat_inj.mp
  rw [Nat.cast_mul, Int.toNat_of_nonneg h]
  push_cast
  exact e

private theorem normalized_step (m a b : ℕ) :
    qInt (b+1) * qInt (m+(b+1)) * P m a (b+1) =
      qInt (a+(b+1)) * qInt (m+a+(b+1)) * P m a b := by
  have e := P_rec m a b
  unfold lo hi at e
  rw [← d_one_mul_qInt (b+1), ← d_one_mul_qInt (m+(b+1)),
      ← d_one_mul_qInt (a+(b+1)), ← d_one_mul_qInt (m+a+(b+1))] at e
  apply mul_left_cancel₀ (pow_ne_zero 2 (d_ne (by decide : 0 < 1)))
  linear_combination e

theorem eval_mono (m a : ℕ) : Monotone fun b => (P m a b).eval 1 := by
  apply monotone_nat_of_le_succ
  intro b
  have e := congrArg (fun p : Poly => p.eval 1) (normalized_step m a b)
  simp only [eval_mul, qInt_one] at e
  apply le_of_mul_le_mul_left _ (show (0:ℤ) < ((b+1:ℕ):ℤ) * ((m+(b+1):ℕ):ℤ) by positivity)
  rw [e]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (by omega) (by omega) (by positivity)
    (by positivity)) (eval_nonneg _ _ _ (by decide))

private theorem coeff_le_eval (m a b i : ℕ) :
    (P m a b).coeff i ≤ (P m a b).eval 1 := by
  rw [eval_eq_sum_range' (n := (P m a b).natDegree+i+1) (by omega)]
  simp only [one_pow, mul_one]
  exact single_le_sum (f := (P m a b).coeff) (fun j _ => (P_shape m a b).nn j)
    (mem_range.mpr (by omega))

theorem width_bound {m a b : ℕ} (hba : b ≤ a) (i : ℕ) :
    (P m a b).coeff i < (2:ℤ)^(width m a-1) := by
  have h : (mass m a a : ℤ) < (2:ℤ)^((mass m a a).log2+1) := by
    exact_mod_cast (Nat.lt_log2_self (n := mass m a a))
  rw [mass_eval] at h
  exact (coeff_le_eval m a b i).trans_lt ((eval_mono m a hba).trans_lt h)

end Narayana.Word
