module

public import Narayana.Word
public import Narayana.PartitionDigits
public import Mathlib.Algebra.Ring.GeomSum

@[expose] public section

noncomputable section
namespace Narayana.Word
open Polynomial Finset

/-! Each radix digit has one guard bit. A successful mask comparison
forces that bit to be set in every digit tested, even before we rule out
truncation of the natural-number subtraction. -/

private theorem digit_and_le {w x y : ℕ} (h : x &&& y = y) (i : ℕ) :
    Digits.digit (2^w) y i ≤ Digits.digit (2^w) x i := by
  have hh : Digits.digit (2^w) (x &&& y) i ≤ Digits.digit (2^w) x i := by
    unfold Digits.digit
    rw [← pow_mul, Nat.and_div_two_pow, Nat.and_mod_two_pow]
    exact Nat.and_le_left
  rwa [h] at hh

private theorem delta_bounds {p : Poly} {H : ℕ} (hp : ∀ j, 0 ≤ p.coeff j)
    (hb : ∀ j, p.coeff j < (H:ℤ)) (i : ℕ) :
    -(H:ℤ) < delta p i ∧ delta p i < (H:ℤ) := by
  cases i with
  | zero =>
    rw [delta_zero]
    have := hp 0
    have := hb 0
    omega
  | succ i =>
    rw [delta_succ]
    have := hp i
    have := hp (i+1)
    have := hb i
    have := hb (i+1)
    omega

theorem increasing_ok {w n z : ℕ} {p : Poly} (hw : 2 ≤ w)
    (hz : (z:ℤ) = p.eval ((2:ℤ)^w)) (hp : ∀ i, 0 ≤ p.coeff i)
    (hb : ∀ i, p.coeff i < (2:ℤ)^(w-1)) (ht : increasing w n z = true) :
    ∀ i, i < n → 0 < delta p i := by
  intro i hi
  let B : ℕ := 2^w
  let H : ℕ := 2^(w-1)
  let rep := ∑ k ∈ range n, B^k
  let diff := z + (rep*H - rep) - (z*B % B^n)
  have hH : 0 < H := by unfold H; positivity
  have hBH : B = H*2 := by
    unfold B H
    rw [← pow_succ, Nat.sub_add_cancel (show 1 ≤ w by omega)]
  have hB : 1 < B := by omega
  have rep_eq : (B^n - 1) / (B - 1) = rep := by
    rw [← geom_sum_mul_of_one_le hB.le n, Nat.mul_div_cancel _ (by omega)]
  have mask : diff &&& (rep*H) = rep*H := by
    simp only [increasing, Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod,
      beq_iff_eq] at ht
    rw [pow_mul, rep_eq] at ht
    exact ht
  have top : Digits.digit B (rep*H) i = H := by
    rw [Nat.mul_comm rep H]
    unfold rep
    rw [Finset.mul_sum]
    exact Digits.unpack (by omega) (fun _ => H) (fun _ => show H < B by omega) i hi
  have guard : H ≤ Digits.digit B diff i := by
    rw [← top]
    exact digit_and_le (w := w) mask i
  -- A truncated subtraction would give zero and could not pass this test.
  have sub : z*B % B^n ≤ z + (rep*H - rep) := by
    by_contra h
    have he : diff = 0 := Nat.sub_eq_zero_of_le (by omega)
    rw [he] at guard
    simp [Digits.digit] at guard
    omega
  let q := d 1 * p + C ((H:ℤ)-1) * qInt n
  have coeff (j : ℕ) (hj : j < n) : q.coeff j = delta p j + ((H:ℤ)-1) := by
    unfold q
    rw [coeff_add, coeff_C_mul, coeff_qInt, ite_eq_left hj, mul_one]
    rfl
  have r : (qInt n).eval (B:ℤ) = (rep:ℤ) := by
    simp [qInt, rep, eval_finsetSum]
  have eval : q.eval (B:ℤ) =
      (z:ℤ) + ((rep:ℤ)*H - rep) - (z:ℤ)*B := by
    have hz' : (z:ℤ) = p.eval (B:ℤ) := by simpa only [B, Nat.cast_pow, Nat.cast_ofNat] using hz
    unfold q
    rw [eval_add, eval_mul, d, eval_sub, eval_one, eval_pow, eval_X, pow_one,
      ← hz', eval_mul, eval_C, r]
    ring
  have residue : Int.ModEq ((B:ℤ)^n) (diff:ℤ) (q.eval (B:ℤ)) := by
    have hr : rep ≤ rep*H := Nat.le_mul_of_pos_right rep hH
    unfold diff
    rw [eval, Int.natCast_sub sub, Int.natCast_add, Int.natCast_sub hr, Int.natCast_mul,
      Int.natCast_emod, Int.natCast_mul, Nat.cast_pow B n]
    exact (Int.ModEq.refl _).sub (Int.mod_modEq _ _)
  have hb' (j : ℕ) : p.coeff j < (H:ℤ) := by
    simpa only [H, Nat.cast_pow, Nat.cast_ofNat] using hb j
  have digits : (Digits.digit B diff i : ℤ) = q.coeff i := by
    apply Start.digit_of_residue (by omega) hi residue
    intro j hj
    rw [coeff j (by omega)]
    have := delta_bounds hp hb' j
    omega
  rw [coeff i hi] at digits
  omega

end Narayana.Word
