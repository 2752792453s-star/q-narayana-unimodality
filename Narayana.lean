import Narayana.Statement
import Narayana.Plateau
import Narayana.WordChecks
import Narayana.Reflect

/-!
# Unimodality of q-m-Narayana polynomials

Conjecture 1 of Rodelet–Causse and Tevlin, with the classification of
the peaks for interior parameters. All proofs, including the two
finite computations, use kernel reduction. No super Catalan
unimodality hypothesis is required.
-/
namespace Narayana

theorem strict_all : ∀ m, 1 ≤ m → StrictAt m :=
  strict_of_series Word.checked

/-- Section 6.4, Conjecture 1, for the polynomial of equation (87). -/
theorem conjecture1 : Conjecture1 := conjecture_of_strict strict_all

/-- Equivalent q-factorial version in the parameters of the manuscript. -/
theorem factorial_statement : FactorialStatement := factorial_form conjecture1

/-- All strict left-hand steps and the one exceptional equality. -/
theorem strict_original : StrictStatement := strict_to_original strict_all

/-- The exact set of degrees reaching the maximum for interior parameters. -/
theorem peak_positions : PeakStatement := peak_positions_of conjecture1 strict_original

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
  intro F b d den num
  have F_eq : F = qFact := by
    funext t
    induction t with
    | zero => simp [F, qFact]
    | succ t ih =>
      change F t = _ at ih
      change (∏ r ∈ range (t+1), qInt (r+1)) = _
      rw [prod_range_succ, qFact, ← ih]
      rfl
  have hn : m+k+b = n := by unfold b; omega
  obtain ⟨p,hp,hu,hd,hc,hpos,_,_⟩ := factorial_statement m k b
  have eqP (q : ℤ[X]) : q * den = num ↔ Equation m k b q := by
    unfold den num Equation
    rw [F_eq, hn]
  have hO := (original_equation m k b p).mpr hp
  rw [hn] at hO
  obtain ⟨q,_,huq,_,hl,hr⟩ := conjecture1 n m k hm hk
  have he := huq p hO
  subst q
  change p.natDegree = d at hd
  rw [hd] at hl hr
  refine ⟨?_, p, ?_, hd, ?_, ?_, ?_, ?_⟩
  · unfold den
    rw [F_eq]
    repeat' first | apply mul_ne_zero | exact qFact_ne _
  · intro q
    rw [eqP]
    exact ⟨hu q, by rintro rfl; exact hp⟩
  · intro i hi
    exact ⟨hpos _ (by omega),hc _ _ (by omega)⟩
  · intro i j hij hj
    exact hl (Set.mem_Iic.mpr (by omega)) (Set.mem_Iic.mpr hj) hij
  · intro i j hi hij
    exact hr (Set.mem_Ici.mpr hi) (Set.mem_Ici.mpr (by omega)) hij
  intro hm' hk' hb
  have hk'' : k < n-m := by omega
  constructor
  · intro i hi
    have h := strict_original n m k p hm hk'' hm' hk' hO i (by omega)
    split at h
    · exact iff_of_true h (by assumption)
    exact iff_of_false (ne_of_lt h) (by assumption)
  · have h := peak_positions n m k p hm hk'' hm' hk' hO
    rwa [hd] at h

/-- A reverse check on the earlier finite algorithm. Its output follows
from the result. The final proof above does not use this evaluation. -/
theorem earlier_check : Check.batch 1 239 = true := Check.batch_from_strict strict_all

end Narayana

#print Narayana.Conjecture1
#print Narayana.Row
#print Narayana.Original
#print Narayana.FactorialStatement
#print Narayana.StrictStatement
#print Narayana.PeakStatement

#check Narayana.conjecture1
#check Narayana.strict_all
#check Narayana.strict_original
#check Narayana.degree_and_mirror
#check Narayana.odd_peak
#check Narayana.four_sevens
#check Narayana.complete_reduction
#check Narayana.peak_positions
#check Narayana.in_full

#print axioms Narayana.four_sevens
#print axioms Narayana.middle108
#print axioms Narayana.positive_circle
#print axioms Narayana.Start.small_product
#print axioms Narayana.large_row
#print axioms Narayana.Word.checked
#print axioms Narayana.complete_reduction
#print axioms Narayana.conjecture1
#print axioms Narayana.factorial_statement
#print axioms Narayana.strict_all
#print axioms Narayana.strict_original
#print axioms Narayana.peak_positions
#print axioms Narayana.earlier_check
#print axioms Narayana.in_full
