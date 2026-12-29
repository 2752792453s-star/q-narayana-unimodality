module

public import Narayana.SmallBounds

@[expose] public section

/-!
Check the short product at an integer base. All congruences here hold for
an arbitrary proposed integer, even one with digits above the cutoff.
-/
namespace Narayana.Start.Short
open Finset Polynomial Check

def baseNum : ℕ := 2^320

def takeDigit (z i : ℕ) : ℕ := (z >>> (320*i)) % baseNum

def good (z i : ℕ) : Bool :=
  let v := takeDigit z i
  decide (v < 2^160) && (if i = 1 then decide (v = 0) else decide (0 < v))

noncomputable def unpack (n z : ℕ) : Poly := trunc n fun i => (takeDigit z i : ℤ)

theorem unpack_coeff {n z k : ℕ} (hk : k < n) :
    (unpack n z).coeff k = (takeDigit z k : ℤ) :=
  trunc_coeff _ _ _ hk

theorem unpack_checked {n z : ℕ} (hc : every (good z) n = true) :
    (∀ i, i < n → |(unpack n z).coeff i| ≤ (2:ℤ)^160) ∧
    NN n (unpack n z) ∧
    (∀ i, i < n → i ≠ 1 → 0 < (unpack n z).coeff i) ∧
    (1 < n → (unpack n z).coeff 1 = 0) := by
  have each (i : ℕ) (hi : i < n) := Bool.and_eq_true_iff.mp ((every_iff _ _).mp hc i hi)
  refine ⟨fun i hi => ?_,fun i hi => ?_,fun i hi h => ?_,fun h => ?_⟩
  · rw [unpack_coeff hi, abs_of_nonneg (Int.natCast_nonneg _)]
    have hb : takeDigit z i < 2^160 := of_decide_eq_true (each i hi).1
    exact_mod_cast hb.le
  · rw [unpack_coeff hi]
    exact Int.natCast_nonneg _
  · rw [unpack_coeff hi]
    have ht := (each i hi).2
    rw [ite_eq_right h] at ht
    exact Int.natCast_pos.mpr (of_decide_eq_true ht)
  · rw [unpack_coeff h]
    have ht := (each 1 h).2
    rw [ite_eq_left rfl] at ht
    exact Int.ofNat_eq_zero.mpr (of_decide_eq_true ht)

private theorem prefix_sum (z n : ℕ) :
    (∑ i ∈ range n, takeDigit z i * baseNum^i) + (z/baseNum^n)*baseNum^n = z := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hd : takeDigit z n = z / baseNum^n % baseNum := by
      rw [takeDigit,Nat.shiftRight_eq_div_pow,pow_mul,baseNum]
    rw [sum_range_succ,hd,pow_succ,← Nat.div_div_eq_div_mul,add_assoc]
    have hm := congrArg (fun x => x * baseNum^n) (Nat.mod_add_div (z/baseNum^n) baseNum)
    rw [add_mul,mul_assoc, mul_comm baseNum ((z / baseNum ^ n / baseNum) * baseNum ^ n),
      mul_assoc] at hm
    rw [hm,ih]

private theorem unpack_eval (z n : ℕ) :
    Int.ModEq ((baseNum:ℤ)^n) ((unpack n z).eval (baseNum:ℤ)) (z:ℤ) := by
  have h : ((∑ i ∈ range n, takeDigit z i * baseNum^i : ℕ) : ℤ) =
      (unpack n z).eval (baseNum:ℤ) := by
    rw [unpack,trunc,eval_finsetSum]
    push_cast
    simp only [eval_mul,eval_C,eval_pow,eval_X]
  have hp := congrArg (fun x : ℕ => (x:ℤ)) (prefix_sum z n)
  rw [Int.natCast_add,h,Int.natCast_mul,Int.natCast_pow] at hp
  rw [Int.modEq_iff_dvd,← eq_sub_iff_add_eq' |>.mpr hp]
  exact dvd_mul_left _ _

/-- Multiply successively by the factors 1 - X^j starting at j = a.
The additional L keeps the natural subtraction exact. -/
def sweep (L a z : ℕ) : ℕ → ℕ
  | 0 => z
  | t+1 =>
    let r := sweep L a z t
    (r + L - ((r <<< (320*(a+t))) &&& (L-1))) &&& (L-1)

def squared (L r : ℕ) : ℕ := (r*r) &&& (L-1)

private theorem step_mod {r L x : ℕ} (hL : 0 < L) :
    Int.ModEq (L:ℤ) (((r + L - ((r*x)%L)) % L : ℕ) : ℤ)
      ((r:ℤ) * (1 - (x:ℤ))) := by
  have hsub : (r*x)%L ≤ r+L := (Nat.mod_lt _ hL).le.trans (Nat.le_add_left _ _)
  rw [Int.natCast_emod, Int.natCast_sub hsub, Int.natCast_add, Int.natCast_emod,
    Int.natCast_mul, mul_sub, mul_one]
  exact (Int.mod_modEq _ _).trans (Int.add_modEq_right.sub (Int.mod_modEq _ _))

theorem sweep_mod (n a z t : ℕ) :
    Int.ModEq ((baseNum:ℤ)^n) (sweep (baseNum^n) a z t : ℤ)
      ((z:ℤ) * (chain a t).eval (baseNum:ℤ)) := by
  induction t with
  | zero =>
    rw [chain,prod_range_zero,eval_one,mul_one]
    exact Int.ModEq.refl _
  | succ t ih =>
    rw [sweep, chain_succ,eval_mul,d,eval_sub,eval_one,eval_pow,eval_X,← mul_assoc]
    have hs := step_mod (L:=baseNum^n) (r:=sweep (baseNum^n) a z t)
      (x:=baseNum^(a+t)) (by unfold baseNum; positivity)
    rw [Int.natCast_pow,Int.natCast_pow] at hs
    apply Int.ModEq.trans _ (ih.mul_right _)
    convert hs using 1
    simp only [Nat.shiftLeft_eq,baseNum,← pow_mul,Nat.and_two_pow_sub_one_eq_mod]

private theorem squared_mod (n u : ℕ) :
    Int.ModEq ((baseNum:ℤ)^n) (squared (baseNum^n) u : ℤ) ((u:ℤ)^2) := by
  have he : squared (baseNum^n) u = (u*u) % (baseNum^n) := by
    simp only [squared, baseNum,← pow_mul,Nat.and_two_pow_sub_one_eq_mod]
  rw [he,Int.natCast_emod,Int.natCast_mul,Int.natCast_pow,← sq]
  exact Int.mod_modEq _ _

theorem compare_mod {n z a s b t : ℕ}
    (hc : sweep (baseNum^n) a z s = squared (baseNum^n) (sweep (baseNum^n) b 1 t)) :
    Int.ModEq ((baseNum:ℤ)^n)
      ((chain a s * unpack n z).eval (baseNum:ℤ))
      (((chain b t)^2).eval (baseNum:ℤ)) := by
  rw [eval_mul,mul_comm,eval_pow]
  have hl := ((unpack_eval z n).mul_right _).trans (sweep_mod n a z s).symm
  rw [hc] at hl
  have hr := sweep_mod n b 1 t
  rw [Int.natCast_one,one_mul] at hr
  exact (hl.trans (squared_mod n _)).trans (hr.pow 2)

theorem compare {z : ℕ} (hg : every (good z) 1765 = true)
    (hc : sweep (baseNum^1765) 2 z 107 =
      squared (baseNum^1765) (sweep (baseNum^1765) 110 1 1655)) :
    EqTo 1765 ((∏ j ∈ Icc 2 108, d j) * unpack 1765 z).coeff
      ((∏ j ∈ Icc 110 1764, (d j)^2) : Poly).coeff := by
  rw [prod_pow,← chain_Icc (a:=2) (t:=107) (b:=108) rfl,
    ← chain_Icc (a:=110) (t:=1655) (b:=1764) rfl]
  exact eq_of_eval (B:=(baseNum:ℤ)) (by decide +kernel) (by decide +kernel)
    (small_chain (unpack_checked hg).1 2 107)
    (fun _ hk => numerator_bound hk) (compare_mod hc)

end Narayana.Start.Short
