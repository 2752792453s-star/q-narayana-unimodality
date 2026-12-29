module

public import Narayana.Partitions
public import Mathlib.Data.Int.ModEq

@[expose] public section

/-!
Bounds and uniqueness for the short signed product. The factor-count
bound is applied to the denominator only. In the numerator each shifted
term consumes at least 110 degrees, even when the factor occurs twice.
-/

noncomputable section
namespace Narayana.Start.Short
open Finset Polynomial Check

def chain (a t : ℕ) : Poly := ∏ j ∈ range t, d (a+j)

theorem chain_succ (a t : ℕ) : chain a (t+1) = chain a t * d (a+t) :=
  prod_range_succ _ _

theorem chain_Icc {a t b : ℕ} (h : a+t = b+1) :
    chain a t = ∏ j ∈ Icc a b, d j := by
  have he : Icc a b = Ico a (a+t) := by
    ext i
    simp only [mem_Icc,mem_Ico]
    omega
  rw [he,prod_Ico_eq_prod_range,Nat.add_sub_cancel_left]
  rfl

private theorem step_coeff (p : Poly) (j k : ℕ) :
    (d j * p).coeff k = p.coeff k - if j ≤ k then p.coeff (k-j) else 0 := by
  rw [← cut_coeff]
  rfl

theorem small_chain {n : ℕ} {R : ℤ} {p : Poly}
    (hp : ∀ i, i < n → |p.coeff i| ≤ R) (a t : ℕ) :
    ∀ i, i < n → |(chain a t * p).coeff i| ≤ R * 2^t := by
  induction t with
  | zero => simpa [chain] using hp
  | succ t ih =>
    intro i hi
    rw [chain_succ, mul_right_comm, mul_comm _ (d _), step_coeff, pow_succ,
      ← mul_assoc, mul_two]
    apply (abs_sub _ _).trans
    apply add_le_add (ih i hi)
    split
    · exact ih _ (by omega)
    · rw [abs_zero]
      exact (abs_nonneg _).trans (ih i hi)

private def band (p : Poly) (r : ℕ) :=
  ∀ k, |p.coeff k| ≤ ((r:ℤ)+1)^(k/110)

private theorem band_step {p : Poly} {j r : ℕ} (hp : band p r) (hj : 110 ≤ j) :
    band (d j * p) (r+1) := by
  intro k
  rw [step_coeff, Nat.cast_add, Nat.cast_one]
  split
  · rename_i h
    cases hk : k/110 with
    | zero => omega
    | succ l =>
      have h₁ := hp k
      rw [hk] at h₁
      have h₂ : |p.coeff (k-j)| ≤ ((r:ℤ)+1)^l :=
        (hp _).trans (pow_le_pow_right₀ (by omega) (by omega))
      apply (abs_sub _ _).trans
      apply (add_le_add h₁ h₂).trans
      calc
        _ = ((r:ℤ)+1)^l * (r+1+1) := by rw [pow_succ]; ring
        _ ≤ ((r:ℤ)+1+1)^l * (r+1+1) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by omega) (by omega) _) (by omega)
        _ = _ := (pow_succ _ _).symm
  · rw [sub_zero]
    exact (hp k).trans (pow_le_pow_left₀ (by omega) (by omega) _)

private theorem band_chain {p : Poly} {r : ℕ} (hp : band p r) (t : ℕ) :
    band (chain 110 t * p) (r+t) := by
  induction t with
  | zero => simpa [chain] using hp
  | succ t ih =>
    rw [chain_succ, mul_right_comm, mul_comm _ (d _), ← Nat.add_assoc]
    exact band_step ih (by omega)

theorem numerator_bound {k : ℕ} (hk : k < 1765) :
    |((chain 110 1655)^2).coeff k| ≤ (3311:ℤ)^16 := by
  have h : band 1 0 := by
    intro i
    rw [coeff_one]
    split <;> norm_num
  have h₁ := band_chain (band_chain h 1655) 1655
  rw [mul_one,← sq] at h₁
  exact (h₁ k).trans (pow_le_pow_right₀ (by decide) (by omega))

/-- First nonzero coefficients remain visible modulo the next power,
even when other coefficients are negative. -/
private theorem zero_of_eval {B : ℤ} {p : Poly} {n : ℕ} (hB : 0 < B)
    (he : B^n ∣ p.eval B) (hp : ∀ i, i < n → |p.coeff i| < B) :
    ∀ k, k < n → p.coeff k = 0 := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk
    have h₁ : B^(k+1) ∣ p.eval B := (pow_dvd_pow _ hk).trans he
    rw [eval_eq_sum_range' (n:=k+1+p.natDegree) (by omega), sum_range_add,
      sum_range_succ] at h₁
    have hz : ∑ i ∈ range k, p.coeff i * B^i = 0 := by
      apply sum_eq_zero
      intro i hi
      rw [ih i (mem_range.mp hi) ((mem_range.mp hi).trans hk),zero_mul]
    rw [hz,zero_add] at h₁
    have h₂ : B^(k+1) ∣ ∑ i ∈ range p.natDegree, p.coeff (k+1+i) * B^(k+1+i) :=
      dvd_sum fun i _ => dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _
    have hd := dvd_sub h₁ h₂
    rw [add_sub_cancel_right,pow_succ',mul_dvd_mul_iff_right (pow_ne_zero _ hB.ne')] at hd
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd
    have := abs_lt.mp (hp k hk)
    omega

theorem eq_of_eval {p q : Poly} {B R S : ℤ} {n : ℕ}
    (hB : 0 < B) (hrs : R + S < B)
    (hp : ∀ k, k < n → |p.coeff k| ≤ R)
    (hq : ∀ k, k < n → |q.coeff k| ≤ S)
    (he : Int.ModEq (B^n) (p.eval B) (q.eval B)) :
    EqTo n p.coeff q.coeff := by
  have hd : B^n ∣ (p-q).eval B := by
    rw [eval_sub]
    exact Int.modEq_iff_dvd.mp he.symm
  have hb : ∀ k, k < n → |(p-q).coeff k| < B := by
    intro k hk
    rw [coeff_sub]
    exact ((abs_sub _ _).trans (add_le_add (hp k hk) (hq k hk))).trans_lt hrs
  intro k hk
  have hz := zero_of_eval hB hd hb k hk
  rw [coeff_sub] at hz
  exact sub_eq_zero.mp hz

end Narayana.Start.Short
