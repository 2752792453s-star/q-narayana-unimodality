module

public import Narayana.Shape

@[expose] public section

/-! Interval multiplication, including the strict product test on page 11. -/
noncomputable section
namespace Narayana
open Finset Polynomial
variable {p q : Poly} {N M i j k : ℕ}

/-- Position k lies in the rising part of the convolution of these two bars. -/
def Rises (N M i j k : ℕ) : Prop :=
  i+j ≤ k ∧ k+i ≤ N+j ∧ k+j ≤ M+i

theorem bar_product (hi : 2*i ≤ N) (hj : 2*j ≤ M) (hk : 2*k ≤ N+M) :
    (0 ≤ delta (bar N i * bar M j) k) ∧
    (Rises N M i j k → delta (bar N i * bar M j) k = 1) := by
  have e : bar N i * bar M j =
      X^(i+j) * (qInt (N+1-2*i) * qInt (M+1-2*j)) := by
    unfold bar
    rw [pow_add]
    ring
  rw [e,delta_shift]
  by_cases h : i+j ≤ k
  · rw [ite_eq_left h, delta, ← mul_assoc, d_one_mul_qInt, d, sub_mul, one_mul,
        coeff_sub, coeff_qInt, coeff_X_pow_mul', coeff_qInt]
    unfold Rises
    split_ifs <;> omega
  · simp [h,Rises]

def contribution (p q : Poly) (N M k i j : ℕ) : ℤ :=
  (delta p i * delta q j) * delta (bar N i * bar M j) k

theorem product_formula (hp : Shape p N) (hq : Shape q M) (k : ℕ) :
    delta (p*q) k =
    ∑ i ∈ range (N/2+1), ∑ j ∈ range (M/2+1), contribution p q N M k i j := by
  have e : p*q = ∑ i ∈ range (N/2+1), ∑ j ∈ range (M/2+1),
      C (delta p i * delta q j) * (bar N i * bar M j) := by
    calc
      _ = (∑ i ∈ range (N/2+1), C (delta p i) * bar N i) *
          (∑ j ∈ range (M/2+1), C (delta q j) * bar M j) :=
            congrArg₂ (· * ·) hp.layers hq.layers
      _ = _ := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_mul]
        ring
  rw [e,delta_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [delta_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold contribution delta
  rw [mul_left_comm (d 1) (C _), coeff_C_mul]

theorem contribution_nn (hp : Hill p N) (hq : Hill q M) (hk : 2*k ≤ N+M)
    (hi : i ∈ range (N/2+1)) (hj : j ∈ range (M/2+1)) :
    0 ≤ contribution p q N M k i j := by
  rw [mem_range] at hi hj
  exact mul_nonneg (mul_nonneg (hp.up i (by omega)) (hq.up j (by omega)))
    (bar_product (by omega) (by omega) hk).1

theorem Hill.mul (hp : Hill p N) (hq : Hill q M) : Hill (p*q) (N+M) := by
  refine ⟨hp.toShape.mul hq.toShape, ?_⟩
  intro k hk
  rw [product_formula hp.toShape hq.toShape]
  exact Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj =>
    contribution_nn hp hq hk hi hj

theorem Hill.product_pos (hp : Hill p N) (hq : Hill q M) (hk : 2*k ≤ N+M)
    (hi : 2*i ≤ N) (hj : 2*j ≤ M) (pi : 0 < delta p i) (qj : 0 < delta q j)
    (h : Rises N M i j k) : 0 < delta (p*q) k := by
  rw [product_formula hp.toShape hq.toShape]
  refine Finset.sum_pos' (fun u hu => Finset.sum_nonneg fun v hv =>
    contribution_nn hp hq hk hu hv) ⟨i, mem_range.mpr (by omega), ?_⟩
  refine Finset.sum_pos' (fun v hv => contribution_nn hp hq hk (mem_range.mpr (by omega)) hv)
    ⟨j, mem_range.mpr (by omega), ?_⟩
  rw [contribution,(bar_product hi hj hk).2 h,mul_one]
  exact mul_pos pi qj

def Strong (p : Poly) (N : ℕ) : Prop :=
  ∀ k, 2 ≤ k → 2*k ≤ N → 0 < delta p k

theorem Hill.product_start (hp : Hill p N) (hq : Hill q M)
    (p0 : 0 < p.coeff 0) (q0 : 0 < q.coeff 0) (hkN : k ≤ N) (hkM : k ≤ M) :
    0 < delta (p*q) k :=
  hp.product_pos hq (by omega) (i := 0) (j := 0) (by omega) (by omega)
    (by simpa using p0) (by simpa using q0) (by unfold Rises; omega)

/-- Strict increase up to the center. Only degree gap 2 needs a condition
on the shorter factor. The gap-2 witnesses have shifts 3 and 2. -/
theorem Hill.product_strict (hp : Hill p N) (hq : Hill q M)
    (p0 : 0 < p.coeff 0) (q0 : 0 < q.coeff 0)
    (order : M ≤ N) (mpos : 1 ≤ M) (hs : Strong p N)
    (gap : N=M+2 → 4 ≤ M ∧ Strong q M)
    (hk : 2*k ≤ N+M) : 0 < delta (p*q) k := by
  by_cases h : k ≤ M
  · exact hp.product_start hq p0 q0 (by omega) h
  by_cases he : N=M+2
  · obtain ⟨hM,hq'⟩ := gap he
    exact hp.product_pos hq hk (i := 3) (j := 2) (by omega) (by omega)
      (hs _ (by decide) (by omega)) (hq' _ (by decide) (by omega)) (by unfold Rises; omega)
  let i := max 2 (k-M)
  have hi : 2*i ≤ N := by unfold i; omega
  exact hp.product_pos hq hk hi (j := 0) (by omega)
    (hs _ (by unfold i; omega) hi) (by simpa using q0) (by unfold Rises i; omega)

end Narayana
