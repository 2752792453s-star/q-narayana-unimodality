module

public import Narayana.Basic

@[expose] public section

/-!
Symmetry and weak monotonicity are separate. In particular a polynomial
with nonnegative coefficients need not have a unimodal coefficient sequence.
Here the parameter N is twice the common center, also for shifted summands.
-/
noncomputable section
namespace Narayana
open Polynomial Finset

def delta (p : Poly) (i : ℕ) : ℤ := (d 1 * p).coeff i

@[simp] theorem delta_zero (p : Poly) : delta p 0 = p.coeff 0 := by
  simp [delta, d]

theorem delta_succ (p : Poly) (i : ℕ) : delta p (i+1) = p.coeff (i+1) - p.coeff i := by
  simp [delta, d, sub_mul]

theorem delta_add (p q : Poly) (i : ℕ) : delta (p+q) i = delta p i + delta q i := by
  simp [delta,mul_add]

theorem delta_shift (p : Poly) (l i : ℕ) :
    delta (X^l * p) i = if l ≤ i then delta p (i-l) else 0 := by
  unfold delta
  rw [mul_left_comm, coeff_X_pow_mul']

theorem delta_sum {ι : Type} (s : Finset ι) (f : ι → Poly) (k : ℕ) :
    delta (∑ i ∈ s, f i) k = ∑ i ∈ s, delta (f i) k := by
  rw [delta, Finset.mul_sum, finsetSum_coeff]
  rfl

structure Shape (p : Poly) (N : ℕ) : Prop where
  bound : ∀ i, N < i → p.coeff i = 0
  mirror : ∀ i j, i + j = N → p.coeff i = p.coeff j
  nn : ∀ i, 0 ≤ p.coeff i

structure Hill (p : Poly) (N : ℕ) : Prop extends Shape p N where
  up : ∀ i, 2*i ≤ N → 0 ≤ delta p i

variable {p q : Poly} {N M : ℕ}

theorem Shape.reflection (h : Shape p N) : reflect N p = p := by
  ext i
  rw [coeff_reflect]
  by_cases hi : i ≤ N
  · rw [revAt_le hi]; exact h.mirror _ _ (by omega)
  · rw [revAt_eq_self_of_lt (by omega)]

theorem Shape.mul (hp : Shape p N) (hq : Shape q M) : Shape (p*q) (N+M) := by
  have h₁ := natDegree_le_iff_coeff_eq_zero.mpr hp.bound
  have h₂ := natDegree_le_iff_coeff_eq_zero.mpr hq.bound
  constructor
  · exact natDegree_le_iff_coeff_eq_zero.mp (natDegree_mul_le.trans (Nat.add_le_add h₁ h₂))
  · intro i j hij
    have he := reflect_mul p q h₁ h₂
    rw [hp.reflection, hq.reflection] at he
    have t := congrArg (fun r : Poly => r.coeff j) he
    change (reflect (N+M) (p*q)).coeff j = _ at t
    rw [coeff_reflect, revAt_le (by omega : j ≤ N+M), show N+M-j=i by omega] at t
    exact t
  · intro i
    rw [coeff_mul]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (hp.nn k.1) (hq.nn k.2)

theorem Shape.shift (h : Shape p N) (l : ℕ) : Shape (X^l * p) (2*l+N) := by
  constructor
  · intro i hi; rw [coeff_X_pow_mul', ite_eq_left (by omega), h.bound _ (by omega)]
  · intro i j hij
    rw [coeff_X_pow_mul', coeff_X_pow_mul']
    split_ifs
    · exact h.mirror _ _ (by omega)
    · exact h.bound _ (by omega)
    · exact (h.bound _ (by omega)).symm
    · rfl
  · intro i; rw [coeff_X_pow_mul']; split <;> [exact h.nn _; omega]

theorem Hill.shift (h : Hill p N) (l : ℕ) : Hill (X^l * p) (2*l+N) := by
  refine ⟨h.toShape.shift l, ?_⟩
  intro i hi
  rw [delta_shift]
  split <;> [exact h.up _ (by omega); omega]

theorem shape_sum {ι : Type} {s : Finset ι} {f : ι → Poly}
    (h : ∀ t ∈ s, Shape (f t) N) : Shape (∑ t ∈ s, f t) N := by
  constructor
  · intro i hi
    rw [finsetSum_coeff]
    exact Finset.sum_eq_zero fun t ht => (h t ht).bound i hi
  · intro i j e
    rw [finsetSum_coeff, finsetSum_coeff]
    exact Finset.sum_congr rfl fun t ht => (h t ht).mirror _ _ e
  · intro i
    rw [finsetSum_coeff]
    exact Finset.sum_nonneg fun t ht => (h t ht).nn _

theorem hill_sum {ι : Type} {s : Finset ι} {f : ι → Poly}
    (h : ∀ t ∈ s, Hill (f t) N) : Hill (∑ t ∈ s, f t) N := by
  refine ⟨shape_sum fun t ht => (h t ht).toShape, ?_⟩
  intro i hi
  rw [delta_sum]
  exact Finset.sum_nonneg fun t ht => (h t ht).up _ hi

theorem Hill.le_left (h : Hill p N) {i j : ℕ} (hij : i ≤ j) (hj : 2*j ≤ N) :
    p.coeff i ≤ p.coeff j := by
  induction j with
  | zero => have : i=0 := (by omega); subst i; exact le_rfl
  | succ j ih =>
    by_cases eq : i = j+1
    · rw [eq]
    · have t := h.up (j+1) hj
      rw [delta_succ] at t
      exact le_trans (ih (by omega) (by omega)) (sub_nonneg.mp t)

theorem Hill.closer (h : Hill p N) {i j : ℕ} (hij : i ≤ j) (hj : i+j ≤ N) :
    p.coeff i ≤ p.coeff j := by
  by_cases hc : 2*j ≤ N
  · exact h.le_left hij hc
  rw [h.mirror j (N-j) (by omega)]
  exact h.le_left (by omega) (by omega)

/-- Consequence stated without delta or doubled indices. -/
theorem Hill.peak (h : Hill p N) :
    MonotoneOn (fun i : ℕ => p.coeff i) (Set.Iic (N/2)) ∧
    AntitoneOn (fun i : ℕ => p.coeff i) (Set.Ici (N/2)) := by
  constructor
  · intro i _ j hj hij
    change j ≤ N/2 at hj
    exact h.le_left hij (by omega)
  · intro i hi j _ hij
    change N/2 ≤ i at hi
    change p.coeff j ≤ p.coeff i
    by_cases h₁ : N < j
    · rw [h.bound _ h₁]; exact h.nn _
    by_cases h₂ : i = j
    · rw [h₂]
    rw [h.mirror j (N-j) (by omega)]
    exact h.closer (by omega) (by omega)

theorem coeff_qInt (n i : ℕ) : (qInt n).coeff i = if i < n then 1 else 0 := by
  simp [qInt, coeff_X_pow, Finset.sum_ite_eq]

theorem one_hill : Hill 1 0 := by
  constructor
  · constructor
    · intro i hi; simp [coeff_one, Nat.ne_of_gt hi]
    · intro i j e; have : i = j := (by omega); rw [this]
    · intro i; simp only [coeff_one]; split <;> omega
  · intro i hi; have : i=0 := (by omega); subst i; simp

/-- Discrete integration of the first differences. -/
theorem sum_delta (p : Poly) (i : ℕ) :
    ∑ j ∈ range (i+1), delta p j = p.coeff i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [sum_range_succ, ih, delta_succ]
    omega

/-- The interval supported on [r,N-r] when 2r ≤ N. -/
def bar (N r : ℕ) : Poly := X^r * qInt (N+1-2*r)

theorem coeff_bar (N r k : ℕ) :
    (bar N r).coeff k = if r ≤ k ∧ r+k ≤ N then 1 else 0 := by
  rw [bar, coeff_X_pow_mul', coeff_qInt]
  split_ifs <;> omega

theorem Shape.layers (h : Shape p N) :
    p = ∑ i ∈ range (N/2+1), C (delta p i) * bar N i := by
  ext k
  rw [finsetSum_coeff]
  simp_rw [coeff_C_mul, coeff_bar, mul_ite, mul_one, mul_zero]
  by_cases hk : k ≤ N
  · let t := min k (N-k)
    have eq : {i ∈ range (N/2+1) | i ≤ k ∧ i+k ≤ N} = range (t+1) := by
      ext i
      simp only [mem_filter,mem_range]
      unfold t
      omega
    rw [← sum_filter, eq, sum_delta]
    unfold t
    by_cases hk' : k ≤ N-k
    · rw [min_eq_left hk']
    rw [min_eq_right (by omega : N-k ≤ k)]
    exact h.mirror _ _ (by omega)
  rw [h.bound _ (by omega)]
  symm
  exact Finset.sum_eq_zero fun i _ => ite_eq_right (by omega)

end Narayana
