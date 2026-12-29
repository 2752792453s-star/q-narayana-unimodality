module

public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.GCongr

@[expose] public section

/-!
The coefficient ring is ℤ. We use the rectangle convention for Gaussian
polynomials: `G a b` is the q-binomial with top index a+b and bottom index a.
All quotient identities are stated as equalities in ℤ[X], with cancellation
only after proving the multiplier is nonzero.
-/
noncomputable section
namespace Narayana
open Polynomial Finset

abbrev Poly := Polynomial ℤ

def d (i : ℕ) : Poly := 1 - X ^ i

@[simp] theorem d_zero : d 0 = 0 := by simp [d]

theorem d_ne {i : ℕ} (hi : 0 < i) : d i ≠ 0 := by
  intro h
  have h' := congrArg (fun p : Poly => p.coeff 0) h
  simp [d, coeff_X_pow, Ne.symm (Nat.ne_of_gt hi)] at h'

theorem d_add (r s : ℕ) : d (r+s) = d r + X^r * d s := by
  unfold d
  rw [pow_add]
  ring

/-- The q-integer [n]. -/
def qInt (n : ℕ) : Poly := ∑ i ∈ range n, X ^ i

theorem d_one_mul_qInt (n : ℕ) : d 1 * qInt n = d n := by
  induction n with
  | zero => simp [qInt]
  | succ n ih =>
    rw [show qInt (n+1) = qInt n + X^n from sum_range_succ _ _, mul_add, ih,
      d_add n 1, mul_comm (d 1)]

def qFact : ℕ → Poly
  | 0 => 1
  | n + 1 => qFact n * qInt (n+1)

/-- The Pochhammer product (q;q)_n. -/
def fac : ℕ → Poly
  | 0 => 1
  | n + 1 => fac n * d (n+1)

theorem fac_succ (n : ℕ) : fac (n+1) = fac n * d (n+1) := rfl

@[simp] theorem fac_ne (n : ℕ) : fac n ≠ 0 := by
  induction n with
  | zero => simp [fac]
  | succ n ih => exact mul_ne_zero ih (d_ne (Nat.succ_pos n))

theorem fac_eq (n : ℕ) : fac n = d 1 ^ n * qFact n := by
  induction n with
  | zero => simp [fac,qFact]
  | succ n ih =>
    rw [fac, qFact, ih, ← d_one_mul_qInt (n+1), pow_succ]
    ring

/-- Gaussian polynomial defined by Pascal recursion, before any shape claims. -/
def G : ℕ → ℕ → Poly
  | 0, _ => 1
  | _+1, 0 => 1
  | r+1, s+1 => G (r+1) s + X^(s+1) * G r (s+1)

@[simp] theorem G_zero (s : ℕ) : G 0 s = 1 := by rw [G]
@[simp] theorem G_right (r : ℕ) : G r 0 = 1 := by cases r <;> rw [G]

theorem G_fac (r s : ℕ) : G r s * (fac r * fac s) = fac (r+s) := by
  induction r generalizing s with
  | zero => simp [fac]
  | succ r ihr =>
    induction s with
    | zero => simp [fac]
    | succ s ihs =>
      rw [G, add_mul]
      have t₁ : G (r+1) s * (fac (r+1) * fac (s+1)) = fac (r+1+s) * d (s+1) := by
        rw [fac_succ s, ← mul_assoc (fac (r+1)), ← mul_assoc, ihs]
      have t₂ : X^(s+1) * G r (s+1) * (fac (r+1) * fac (s+1)) =
          X^(s+1) * fac (r+(s+1)) * d (r+1) := by
        rw [fac_succ r, ← ihr (s+1)]
        ring
      rw [t₁, t₂, show r+(s+1) = r+1+s by omega, ← Nat.add_assoc (r+1) s 1, fac_succ (r+1+s),
        show d (r+1+s+1) = d (s+1) + X^(s+1)*d (r+1) by
          rw [← d_add, show s+1+(r+1) = r+1+s+1 by omega]]
      ring

theorem G_qFact (r s : ℕ) : G r s * (qFact r * qFact s) = qFact (r+s) := by
  have e := G_fac r s
  rw [fac_eq,fac_eq,fac_eq,pow_add] at e
  apply mul_left_cancel₀ (pow_ne_zero (r+s) (d_ne (by decide : 0 < 1)))
  rw [pow_add, ← e]
  ring

theorem G_symm (r s : ℕ) : G r s = G s r := by
  apply mul_right_cancel₀ (mul_ne_zero (fac_ne r) (fac_ne s))
  rw [G_fac, mul_comm (fac r), G_fac, Nat.add_comm]

theorem G_ne (r s : ℕ) : G r s ≠ 0 := by
  intro h
  have e := G_fac r s
  rw [h,zero_mul] at e
  exact fac_ne _ e.symm

/-- Doubled center, equal to the degree of the Narayana polynomial. -/
def D (m a b : ℕ) : ℕ := m*m + 2*a*b

/-- Numerator and denominator in the factorial description. -/
def top (m a b : ℕ) : Poly := fac (2*m) * fac (a+b) * fac (m+a+b)
def bot (m a b : ℕ) : Poly := fac m * fac a * fac b * fac (m+a) * fac (m+b)
def Spec (m a b : ℕ) (p : Poly) : Prop := p * bot m a b = top m a b

theorem bot_ne (m a b : ℕ) : bot m a b ≠ 0 := by
  unfold bot
  repeat' first | apply mul_ne_zero | exact fac_ne _

theorem Spec.unique {m a b : ℕ} {p r : Poly} (hp : Spec m a b p) (hr : Spec m a b r) :
    p = r := mul_right_cancel₀ (bot_ne m a b) (hp.trans hr.symm)

theorem Spec.swap {m a b : ℕ} {p : Poly} (hp : Spec m a b p) : Spec m b a p := by
  unfold Spec top bot at *
  rw [Nat.add_comm b a, show m+b+a=m+a+b by omega, ← hp]
  ring

/-- Original equation (87).  The two rectangles are n choose k and
n choose k+m.  The hypotheses m ≤ n, k ≤ n-m are supplied at the use site. -/
def Original (n m k : ℕ) (p : Poly) : Prop :=
  p * G m (n-m) = G m m * G k (n-k) * G (k+m) (n-(k+m))

theorem original_iff (m a b : ℕ) (p : Poly) :
    Original (m+a+b) m a p ↔ Spec m a b p := by
  unfold Original Spec top bot
  rw [show m+a+b-m = a+b by omega, show m+a+b-a = m+b by omega,
    show m+a+b-(a+m) = b by omega, Nat.add_comm a m]
  let w := fac m * fac m * fac a * fac (m+b) * fac (m+a) * fac b * fac (a+b)
  have hw : w ≠ 0 := by
    unfold w
    repeat' first | apply mul_ne_zero | exact fac_ne _
  have h₁ : p * G m (a+b) * w =
      p * (fac m * fac a * fac b * fac (m+a) * fac (m+b)) * fac (m+a+b) := by
    rw [Nat.add_assoc m a b, ← G_fac m (a+b)]
    unfold w
    ring
  have h₂ : G m m * G a (m+b) * G (m+a) b * w =
      fac (2*m) * fac (a+b) * fac (m+a+b) * fac (m+a+b) := by
    calc
      _ = (G m m * (fac m * fac m)) * (G a (m+b) * (fac a * fac (m+b))) *
          (G (m+a) b * (fac (m+a) * fac b)) * fac (a+b) := by unfold w; ring
      _ = _ := by
        rw [G_fac, G_fac, G_fac, two_mul, show a+(m+b)=m+a+b by omega]
        ring
  constructor
  · intro e
    apply mul_right_cancel₀ (fac_ne (m+a+b))
    rw [← h₁, ← h₂, e]
  · intro e
    apply mul_right_cancel₀ hw
    rw [h₁, h₂, e]

theorem spec_edge (m a : ℕ) : Spec m a 0 (G m m) := by
  unfold Spec top bot
  rw [two_mul, ← G_fac m m, Nat.add_zero, Nat.add_zero, Nat.add_zero, show fac 0 = 1 by rfl]
  ring

theorem spec_base (a b : ℕ) : Spec 0 a b (G a b * G a b) := by
  unfold Spec top bot
  simp only [zero_add, fac, ← G_fac a b]
  ring
end Narayana
