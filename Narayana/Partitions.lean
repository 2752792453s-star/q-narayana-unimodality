module

public import Narayana.Steps

@[expose] public section

noncomputable section
namespace Narayana.Start
open Finset Polynomial Check

/-! Truncated polynomial profiles used in the small-degree certificate. -/

def trunc (n : ℕ) (f : ℕ → ℤ) : Poly :=
  ∑ j ∈ range n, C (f j) * X^j

theorem trunc_coeff (n : ℕ) (f : ℕ → ℤ) :
    EqTo n (trunc n f).coeff f := by
  intro j hj
  simp [trunc,hj]

theorem cut_coeff (x : ℕ) (p : Poly) :
    cut x p.coeff = (d x * p).coeff := by
  funext i
  simp only [d,sub_mul,one_mul,coeff_sub,coeff_X_pow_mul',cut,lag]

theorem coeff_congr {n : ℕ} {p q : Poly} (h : EqTo n p.coeff q.coeff) (r : Poly) :
    EqTo n (r*p).coeff (r*q).coeff := by
  intro i hi
  rw [coeff_mul,coeff_mul]
  refine sum_congr rfl fun x hx => ?_
  have := mem_antidiagonal.mp hx
  rw [h x.2 (by omega)]

def NN (n : ℕ) (p : Poly) := ∀ k, k < n → 0 ≤ p.coeff k
def Pos (n : ℕ) (p : Poly) := ∀ k, k < n → 0 < p.coeff k

end Narayana.Start
