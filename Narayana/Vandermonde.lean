module

public import Narayana.Pfaff

@[expose] public section

/-! The second expansion: the super Catalan factors enter via their
defining equalities. This file does not assume that they are unimodal. -/
noncomputable section
namespace Narayana
open Polynomial Finset

def SuperSpec (m j : ℕ) (p : Poly) : Prop :=
  p * (fac m * fac j * fac (m+j)) = fac (2*m) * fac (2*j)

theorem SuperSpec.unique {m j : ℕ} {p r : Poly} (hp : SuperSpec m j p)
    (hr : SuperSpec m j r) : p = r :=
  mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (fac_ne m) (fac_ne j)) (fac_ne (m+j)))
    (hp.trans hr.symm)

theorem super_edge (m : ℕ) : SuperSpec m 0 (G m m) := by
  unfold SuperSpec
  rw [Nat.add_zero,two_mul, show 2*0 = 0 by rfl, show fac 0 = 1 by rfl, mul_one,mul_one,G_fac]

def VH (m a j : ℕ) (r : Poly) : Prop :=
  r * (fac m * fac j * fac (m+j) * fac (a-j)) = fac (2*m) * fac (a+j)

theorem SuperSpec.head {m a j : ℕ} {p : Poly} (h : SuperSpec m j p) (hj : j ≤ a) :
    VH m a j (G (2*j) (a-j) * p) := by
  unfold VH
  apply mul_right_cancel₀ (fac_ne (2*j))
  calc
    _ = (p * (fac m * fac j * fac (m+j))) *
         (G (2*j) (a-j) * (fac (2*j) * fac (a-j))) := by ring
    _ = _ := by
      unfold SuperSpec at h
      rw [h, G_fac,show 2*j+(a-j)=a+j by omega]
      ring

theorem head_next {m a j : ℕ} {p r : Poly} (hj : j < a)
    (hp : VH m a j p) (hr : VH m a (j+1) r) :
    lo m (j+1) * r = d (a-j) * d (a+j+1) * p := by
  let w := fac m * fac j * fac (m+j) * fac (a-(j+1))
  have e : r * (fac m * fac (j+1) * fac (m+(j+1)) * fac (a-(j+1))) =
      lo m (j+1) * r * w := by
    unfold w lo
    rw [← Nat.add_assoc m j 1, fac_succ (m+j), fac_succ j]
    ring
  have e' : d (a-j) * w = fac m * fac j * fac (m+j) * fac (a-j) := by
    unfold w
    rw [show a-j=a-(j+1)+1 by omega, fac_succ (a-(j+1))]
    ring
  have hw : w ≠ 0 := by
    unfold w
    repeat' first | apply mul_ne_zero | exact fac_ne _
  apply mul_right_cancel₀ hw
  unfold VH at *
  rw [← e,hr, ← Nat.add_assoc a j 1, fac_succ (a+j)]
  calc
    _ = (p * (fac m * fac j * fac (m+j) * fac (a-j))) * d (a+j+1) := by rw [hp]; ring
    _ = _ := by rw [← e']; ring

def vTerm (m a : ℕ) (T : ℕ → Poly) (j l : ℕ) : Poly :=
  X^(J m j) * (G (a+j) l * (G (2*j) (a-j) * T j))

theorem v_local (m a : ℕ) (T : ℕ → Poly) (j l : ℕ) (hj : j<a)
    (h₀ : SuperSpec m j (T j)) (h₁ : SuperSpec m (j+1) (T (j+1))) :
    LocalStep m a (vTerm m a T) j l := by
  let B (i : ℕ) := G (2*i) (a-i) * T i
  have step : lo m (j+1) * B (j+1) = d (a-j) * d (a+j+1) * B j :=
    head_next hj (h₀.head (by omega)) (h₁.head (by omega))
  have e : X^l * X^(J m (j+1)) = (X : Poly)^(m+2*j+(l+1)) * X^(J m j) := by
    rw [← pow_add, ← pow_add, J_next]; congr 1; omega
  let u := m+2*j+(l+1)
  have dd : d (m+a+(j+(l+1))) = d u + X^u * d (a-j) := by
    rw [← d_add,show u+(a-j)=m+a+(j+(l+1)) by unfold u; omega]
  unfold LocalStep vTerm hi
  change d (l+1) * d u * (X^(J m j) * (G (a+j) (l+1) * B j)) +
    X^l * lo m (j+1) * (X^(J m (j+1)) * (G (a+(j+1)) l * B (j+1))) =
    _ * (X^(J m j) * (G (a+j) l * B j))
  rw [← Nat.add_assoc a j 1,dd,show a+(j+(l+1))=a+j+l+1 by omega]
  calc
    _ = (d (l+1) * G (a+j) (l+1)) * d u * X^(J m j) * B j +
      (X^l * X^(J m (j+1))) * (lo m (j+1) * B (j+1)) * G (a+j+1) l := by ring
    _ = _ := by
      rw [G_step,e,step]
      change _ + X^u * X^(J m j) * _ * _ = _
      linear_combination X^u * X^(J m j) * d (a-j) * B j * G_side (a+j) l

theorem v_spec (m a b : ℕ) (T : ℕ → Poly) (hba : b ≤ a)
    (h : ∀ j, j ≤ b → SuperSpec m j (T j)) :
    Spec m a b (diag (vTerm m a T) b) := by
  apply diag_spec
  · have e := (h 0 (Nat.zero_le _)).unique (super_edge m)
    simp [vTerm,J,e]
  · intro j l hj
    exact v_local m a T j l (by omega) (h j (by omega)) (h (j+1) (by omega))

def TD (m j : ℕ) := m*m + j*j - m*j

theorem v_center {a j : ℕ} (m l : ℕ) (hj : j ≤ a) :
    2*J m j + ((a+j)*l + (2*j*(a-j)+ TD m j)) =
      m*m+a*(j+l)+j*(a+(j+l)+m) := by
  have h : m*j ≤ m*m+j*j := by nlinarith [sq_nonneg ((m : ℤ)-j)]
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [Nat.add_sub_cancel_left]
  unfold J TD
  apply Nat.add_right_cancel (m := m*j)
  rw [Nat.add_assoc, Nat.add_assoc, Nat.add_assoc, Nat.add_assoc (2*j*u), Nat.sub_add_cancel h]
  ring

end Narayana
