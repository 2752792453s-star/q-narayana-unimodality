module

public import Narayana.WordBound
public import Narayana.WordMask
public import Narayana.Checking

@[expose] public section

noncomputable section
namespace Narayana.Word
open Polynomial

/-! The packed recurrence uses integer shifts and divisions. We identify
its values by the polynomial identities, so every division is exact. -/

private theorem shift_sub (w t z : ℕ) :
    (z <<< (w*t)) - z = ((2^w)^t - 1)*z := by
  rw [Nat.shiftLeft_eq, pow_mul, Nat.sub_mul, one_mul, Nat.mul_comm z]

private theorem rectangle_code (w m t : ℕ) :
    rectangle w m t = Digits.gCode (2^w) m t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [rectangle, Digits.gCode, shift_sub, mul_one, ih]

theorem rectangle_eval {w : ℕ} (hw : 2 ≤ w) (m a : ℕ) :
    (rectangle w m m : ℤ) = (P m a 0).eval ((2:ℤ)^w) := by
  rw [P_edge, rectangle_code, Digits.gCode_eval (Nat.one_lt_pow (by omega) (by decide))]
  push_cast
  rfl

theorem advance_eval {w m a b z : ℕ} (hw : 2 ≤ w)
    (hz : (z:ℤ) = (P m a b).eval ((2:ℤ)^w)) :
    (advance w m a (b+1) z : ℤ) = (P m a (b+1)).eval ((2:ℤ)^w) := by
  have e := congrArg (fun q : Poly => q.eval ((2:ℤ)^w)) (P_rec m a b)
  simp only [lo, hi, d, eval_mul, eval_sub, eval_one, eval_pow, eval_X] at e
  have hB : 1 < (2:ℕ)^w := Nat.one_lt_pow (by omega) (by decide)
  have h₁ := Nat.one_lt_pow (show b+1 ≠ 0 by omega) hB
  have h₂ := Nat.one_lt_pow (show m+(b+1) ≠ 0 by omega) hB
  have h₃ := Nat.one_lt_pow (show a+(b+1) ≠ 0 by omega) hB
  have h₄ := Nat.one_lt_pow (show m+a+(b+1) ≠ 0 by omega) hB
  have nn := eval_nonneg m a (b+1) (show (0:ℤ) ≤ 2^w by positivity)
  rw [← Int.toNat_of_nonneg nn, Int.ofNat_inj]
  symm
  simp only [advance, shift_sub, mul_one, Nat.div_div_eq_div_mul]
  apply Nat.eq_div_of_mul_eq_right (mul_ne_zero (by omega) (by omega))
  apply Int.ofNat_inj.mp
  rw [Nat.cast_mul, Int.toNat_of_nonneg nn, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_sub h₁.le, Nat.cast_sub h₂.le, Nat.cast_sub h₃.le, Nat.cast_sub h₄.le]
  push_cast
  rw [hz]
  linear_combination e

theorem row_ok {m a j count z : ℕ} (he : j+count ≤ a) (hne : ¬ (m=3 ∧ a=1))
    (hz : (z:ℤ) = (P m a j).eval ((2:ℤ)^width m a))
    (ht : row (width m a) m a j count z = true) :
    ∀ b, j < b → b ≤ j+count → Sharp m a b := by
  induction count generalizing j z with
  | zero => intro b h₁ h₂; omega
  | succ t ih =>
    rw [row, Bool.and_eq_true] at ht
    have hw : 2 ≤ width m a := by unfold width; omega
    have next := advance_eval hw hz
    intro b hj hb
    by_cases h : b = j+1
    · subst b
      have pos := increasing_ok hw next (P_shape _ _ _).nn (width_bound (by omega)) ht.1
      intro i hi
      refine ⟨by unfold Exceptional; omega, fun _ => pos i ?_⟩
      rw [D, Nat.mul_assoc] at hi
      omega
    · exact ih (j := j+1) (by omega) next ht.2 b (by omega) (by omega)

theorem one_regular {m a b : ℕ} (hne : ¬ (m=3 ∧ a=1)) (h : one m a = true)
    (hb : 1 ≤ b) (hba : b ≤ a) : Sharp m a b := by
  have hn : ¬ (m == 3 && a == 1) = true := by
    simpa only [Bool.and_eq_true, beq_iff_eq] using hne
  rw [one, ite_eq_right hn] at h
  have hw : 2 ≤ width m a := by unfold width; omega
  exact row_ok (by omega) hne (rectangle_eval hw m a) h b hb (by omega)

end Narayana.Word
