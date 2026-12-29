module

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Reverse

/-!
# Unimodality and peak positions of the q-Narayana numbers of type m

This is Conjecture 1 of Rodelet–Causse and Tevlin, Section 6.4, in the
q-factorial form of their equation (87), with a classification of the maxima.
For 0 ≤ m ≤ n and 0 ≤ k ≤ n − m, let b = n − m − k. The geometric sums define
the polynomial q-factorial F. Cross multiplication specifies a unique integer
polynomial p because the denominator is nonzero. Its coefficients are positive
on the support, symmetric, and weakly increase to the center and then decrease.
For positive m, k, b the only equality strictly within the increasing half
occurs at n = 5, m = 3, k = 1, between indices 4 and 5. The exceptional four
maxima are at 4 through 7. In every other interior case only the one or two
central indices maximize. The denominator, hypotheses, and range include
the boundary cases for weak unimodality. No additional hypothesis is used.
-/

public section
namespace Narayana

open Finset Polynomial in
/-- Complete statement using only natural numbers, integer polynomials and
finite sums and products. Here b = n - m - k. No project definitions
are needed to read the type of this theorem. -/
theorem in_full (n m k : ℕ) (hm : m ≤ n) (hk : k ≤ n - m) :
    let F : ℕ → ℤ[X] := fun s => ∏ r ∈ range s, ∑ j ∈ range (r + 1), X ^ j
    let b := n - m - k
    let d := m*m + 2*k*b
    let den := F m * F k * F b * F (m+k) * F (m+b)
    let num := F (2*m) * F (k+b) * F n
    den ≠ 0 ∧ ∃ p : ℤ[X],
      (∀ q : ℤ[X], q * den = num ↔ q = p) ∧
      p.natDegree = d ∧
      (∀ i, i ≤ d → 0 < p.coeff i ∧ p.coeff i = p.coeff (d-i)) ∧
      (∀ i j : ℕ, i ≤ j → j ≤ d/2 → p.coeff i ≤ p.coeff j) ∧
      (∀ i j : ℕ, d/2 ≤ i → i ≤ j → p.coeff j ≤ p.coeff i) ∧
      (0 < m → 0 < k → 0 < b →
        (∀ i : ℕ, i+1 ≤ d/2 →
          (p.coeff i = p.coeff (i+1) ↔ n = 5 ∧ m = 3 ∧ k = 1 ∧ i = 4)) ∧
        (∀ i : ℕ, (∀ j : ℕ, p.coeff j ≤ p.coeff i) ↔
          if n = 5 ∧ m = 3 ∧ k = 1 then 4 ≤ i ∧ i ≤ 7
          else i = d/2 ∨ i = (d+1)/2)) := by
  sorry

open Finset Polynomial in
/-- Complete coefficient list in the exceptional case n = 5, m = 3, k = 1.
The identity is the same cross-multiplied quotient as in the general theorem. -/
theorem exceptional_coefficients :
    let F : ℕ → ℤ[X] := fun s => ∏ r ∈ range s, ∑ j ∈ range (r + 1), X ^ j
    ∃ p : ℤ[X],
      p * (F 3 * F 1 * F 1 * F 4 * F 4) = F 6 * F 2 * F 5 ∧
      (List.range 12).map (fun i => p.coeff i) =
        [1, 2, 3, 5, 7, 7, 7, 7, 5, 3, 2, 1] := by
  sorry

end Narayana
