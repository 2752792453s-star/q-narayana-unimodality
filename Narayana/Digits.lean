module

public import Narayana.Gaussian
public import Narayana.Diagonal
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
Exact base-B coefficient extraction in the kernel. The algorithm uses
only arithmetic on natural numbers, including division. We prove the
absence of carries before reading any digit.
-/
namespace Narayana.Digits
open Polynomial Finset

def digit (B z i : ℕ) := z / B^i % B

theorem unpack {B n : ℕ} (hB : 0 < B) (f : ℕ → ℕ) (hf : ∀ j, f j < B)
    (i : ℕ) (hi : i < n) :
    digit B (∑ j ∈ range n, f j * B^j) i = f i := by
  induction n generalizing f i with
  | zero => omega
  | succ n ih =>
    have h : (∑ j ∈ range (n+1), f j * B^j) =
        f 0 + B * ∑ j ∈ range n, f (j+1) * B^j := by
      rw [sum_range_succ',add_comm,pow_zero,mul_one,Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_succ]; ring
    rw [h,digit]
    cases i with
    | zero => rw [pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (hf 0)]
    | succ i =>
      rw [pow_succ',← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ hB,
          Nat.div_eq_of_lt (hf 0),zero_add]
      exact ih (fun j => f (j+1)) (fun j => hf _) i (by omega)

theorem read_coeff {B i : ℕ} {p : Poly} (hB : 0 < B)
    (hp : ∀ j, 0 ≤ p.coeff j) (hn : ∀ j, p.coeff j < (B:ℤ))
    {z : ℕ} (hz : (z:ℤ) = p.eval (B:ℤ)) : (digit B z i : ℤ) = p.coeff i := by
  let n := p.natDegree+i+1
  let f := fun j => (p.coeff j).toNat
  have hf : ∀ j, f j < B := fun j => by have := hn j; unfold f; omega
  have eq : z = ∑ j ∈ range n, f j * B^j := by
    apply Int.ofNat_inj.mp
    rw [hz,eval_eq_sum_range' (n:=n) (by unfold n; omega)]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show (f j : ℤ) = p.coeff j from Int.toNat_of_nonneg (hp _)]
  rw [eq,unpack hB f hf _ (by unfold n; omega)]
  exact Int.toNat_of_nonneg (hp _)

theorem g_bound (a b i : ℕ) : (G a b).coeff i ≤ (2:ℤ)^(a+b) := by
  induction a generalizing b i with
  | zero =>
    simp only [G_zero,coeff_one]
    split
    · exact one_le_pow₀ (by decide)
    · positivity
  | succ a ia =>
    induction b with
    | zero =>
      simp only [G_right,coeff_one]
      split
      · exact one_le_pow₀ (by decide)
      · positivity
    | succ b ib =>
      rw [G,coeff_add,coeff_X_pow_mul',← Nat.add_assoc (a+1) b 1,pow_succ]
      have h := ia (b+1) (i-(b+1))
      rw [show a+(b+1)=a+1+b by omega] at h
      split <;> linarith [show (0:ℤ) ≤ 2^(a+1+b) by positivity]

def gCode (B a : ℕ) : ℕ → ℕ
  | 0 => 1
  | b+1 => (B^(a+b+1)-1) * gCode B a b / (B^(b+1)-1)

theorem gCode_eval {B : ℕ} (hB : 1 < B) (a b : ℕ) :
    (gCode B a b : ℤ) = (G a b).eval (B:ℤ) := by
  induction b with
  | zero => simp [gCode]
  | succ b ih =>
    have eq := congrArg (fun p : Poly => p.eval (B:ℤ)) (G_step a b)
    simp only [d,eval_mul,eval_sub,eval_one,eval_pow,eval_X] at eq
    have h₁ := Nat.one_lt_pow (show b+1 ≠ 0 by omega) hB
    have h₂ := Nat.one_lt_pow (show a+b+1 ≠ 0 by omega) hB
    have he : (0:ℤ) ≤ (G a (b+1)).eval (B:ℤ) := by
      rw [eval_eq_sum_range]
      exact Finset.sum_nonneg fun j _ => mul_nonneg ((G_shape _ _).nn _) (by positivity)
    rw [gCode, ← Int.toNat_of_nonneg he, Int.ofNat_inj]
    symm
    apply Nat.eq_div_of_mul_eq_right (by omega)
    apply Int.ofNat_inj.mp
    rw [Nat.cast_mul,Nat.cast_mul,Int.toNat_of_nonneg he,ih,
        Nat.cast_sub h₁.le,Nat.cast_sub h₂.le]
    push_cast
    linear_combination -eq

def gCoeff (a b i : ℕ) : ℕ :=
  let B := 2^(a+b+1)
  digit B (gCode B a b) i

theorem gCoeff_eq (a b i : ℕ) : (gCoeff a b i : ℤ) = (G a b).coeff i := by
  have hB := Nat.one_lt_pow (show a+b+1 ≠ 0 by omega) (show 1 < (2:ℕ) by decide)
  refine read_coeff (by omega) (G_shape a b).nn ?_ (gCode_eval hB a b)
  intro j
  push_cast
  exact lt_of_le_of_lt (g_bound a b j) (pow_lt_pow_right₀ (by decide) (by omega))

end Narayana.Digits
