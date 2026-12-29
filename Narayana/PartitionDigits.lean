module

public import Narayana.Partitions
public import Narayana.Digits
public import Mathlib.Data.Int.ModEq

@[expose] public section

noncomputable section
namespace Narayana.Start
open Finset Polynomial Check

/-- Reading digit k only needs the bounds through k and a residue
modulo a power of B strictly above k. Higher coefficients are unrestricted. -/
theorem digit_of_residue {n B z k : ℕ} {p : Poly} (hB : 0 < B) (hk : k < n)
    (hz : Int.ModEq ((B:ℤ)^n) (z:ℤ) (p.eval (B:ℤ)))
    (hp : ∀ i, i ≤ k → 0 ≤ p.coeff i ∧ p.coeff i < (B:ℤ)) :
    (Digits.digit B z k : ℤ) = p.coeff k := by
  let f := fun i => if i ≤ k then (p.coeff i).toNat else 0
  have hf (i : ℕ) : f i < B := by
    unfold f
    split
    · rename_i hi
      have := hp i hi
      omega
    · exact hB
  have he (i : ℕ) (hi : i ≤ k) : (f i : ℤ) = p.coeff i := by
    rw [show f i = _ from ite_eq_left hi, Int.toNat_of_nonneg (hp i hi).1]
  let w := ∑ i ∈ range (k+1), f i * B^i
  have hw : Int.ModEq ((B:ℤ)^(k+1)) (w:ℤ) (p.eval (B:ℤ)) := by
    have hprefix : (w:ℤ) = ∑ i ∈ range (k+1), p.coeff i * (B:ℤ)^i := by
      unfold w
      push_cast
      refine sum_congr rfl fun i hi => ?_
      rw [he i (Nat.le_of_lt_succ (mem_range.mp hi))]
    rw [Int.modEq_iff_dvd,eval_eq_sum_range' (n:=k+1+p.natDegree) (by omega),
      sum_range_add,hprefix,add_sub_cancel_left]
    exact dvd_sum fun i _ => dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _
  have hzw : z % B^(k+1) = w % B^(k+1) := by
    apply Int.natCast_modEq_iff.mp
    rw [Int.natCast_pow]
    exact (hz.of_dvd (pow_dvd_pow _ hk)).trans hw.symm
  have hd : Digits.digit B z k = Digits.digit B w k := by
    rw [pow_succ] at hzw
    rw [Digits.digit,Digits.digit,← Nat.mod_mul_right_div_self,
      ← Nat.mod_mul_right_div_self w,hzw]
  rw [hd,show Digits.digit B w k = f k from Digits.unpack hB f hf k (Nat.lt_succ_self k)]
  exact he k le_rfl

end Narayana.Start
