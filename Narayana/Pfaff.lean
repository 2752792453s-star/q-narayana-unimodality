module

public import Narayana.Diagonal

@[expose] public section

/-! The centered q-Pfaff–Saalschütz expansion, with a = m + c. -/
noncomputable section
namespace Narayana
open Polynomial Finset

def seed (m c j : ℕ) (p : Poly) : Prop :=
  if j ≤ c then Spec m j (c-j) p else p = 0

theorem adjacent {m j t : ℕ} {p r : Poly} (hp : Spec m j (t+1) p)
    (hr : Spec m (j+1) t r) :
    lo m (j+1) * r = d (m+t+1) * d (t+1) * p := by
  let w := bot m j t
  have e : bot m (j+1) t = lo m (j+1) * w := by
    unfold w bot lo
    rw [← Nat.add_assoc m j 1, fac_succ (m+j), fac_succ j]
    ring
  have e' : bot m j (t+1) = d (m+t+1) * d (t+1) * w := by
    unfold w
    rw [bot_succ,lo, ← Nat.add_assoc m t 1]
    ring
  have f : top m (j+1) t = top m j (t+1) := by
    unfold top
    rw [show j+1+t=j+(t+1) by omega, show m+(j+1)+t=m+j+(t+1) by omega]
  unfold Spec at *
  rw [e,f] at hr
  rw [e'] at hp
  apply mul_right_cancel₀ (show w ≠ 0 from bot_ne _ _ _)
  rw [mul_comm _ r, mul_comm _ p, mul_assoc, mul_assoc _ (d _ * d _)]
  exact hr.trans hp.symm

theorem seed_next {m c j : ℕ} {p r : Poly} (hj : j ≤ c)
    (hp : seed m c j p) (hr : seed m c (j+1) r) :
    lo m (j+1) * r = d (m+c-j) * d (c-j) * p := by
  unfold seed at hp hr
  rw [ite_eq_left hj] at hp
  by_cases h : j+1 ≤ c
  · rw [ite_eq_left h] at hr
    rw [show c-j=c-(j+1)+1 by omega] at hp ⊢
    rw [show m+c-j=m+(c-(j+1))+1 by omega]
    exact adjacent hp hr
  rw [ite_eq_right h] at hr
  rw [hr,show c-j=0 by omega]
  simp

theorem pfaff_d (m c j t : ℕ) (hj : j ≤ c) :
    d (m+2*j+t) * d (2*(m+c)+t) + X^(m+2*j+t) * d (m+c-j) * d (c-j)
      = hi m (m+c) (j+t) := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [show m+(j+u)-j=m+u by omega,show j+u-j=u by omega]
  unfold hi d
  simp only [two_mul,pow_add]
  ring

def J (m j : ℕ) := j * (j+m)

theorem J_next (m j : ℕ) : J m (j+1) = m+2*j+1 + J m j := by unfold J; ring

def pfTerm (m c : ℕ) (B : ℕ → Poly) (j l : ℕ) : Poly :=
  X^(J m j) * (G (2*(m+c)) l * B j)

theorem pf_local (m c : ℕ) (B : ℕ → Poly) (h : ∀ j, seed m c j (B j)) (j l : ℕ) :
    LocalStep m (m+c) (pfTerm m c B) j l := by
  unfold LocalStep pfTerm
  by_cases hj : j ≤ c
  · have step := seed_next hj (h j) (h (j+1))
    have gstep := G_step (2*(m+c)) l
    rw [Nat.add_assoc (2*(m+c)) l 1] at gstep
    have e : X^l * X^(J m (j+1)) = (X : Poly)^(m+2*j+(l+1)) * X^(J m j) := by
      rw [← pow_add, ← pow_add, J_next]
      congr 1
      omega
    rw [← pfaff_d m c j (l+1) hj]
    calc
      _ = X^(J m j) * d (m+2*j+(l+1)) * (d (l+1) * G (2*(m+c)) (l+1)) * B j +
          (X^l * X^(J m (j+1))) * (lo m (j+1) * B (j+1)) * G (2*(m+c)) l := by ring
      _ = _ := by rw [e,step,gstep]; ring
  · have f : B j = 0 := by simpa [seed,hj] using h j
    have g : B (j+1) = 0 := by simpa [seed,show ¬j+1≤c by omega] using h (j+1)
    simp [f,g]

/-- Formula (1) of the draft. The zero extension removes any convention
about binomial coefficients with invalid indices. -/
theorem pf_spec (m c b : ℕ) (B : ℕ → Poly) (h : ∀ j, seed m c j (B j)) :
    Spec m (m+c) b (diag (pfTerm m c B) b) := by
  apply diag_spec
  · have t : Spec m 0 c (B 0) := by simpa [seed] using h 0
    have e := t.unique (spec_edge m c).swap
    simp [pfTerm,J,e]
  · exact fun j l _ => pf_local m c B h j l

theorem pf_center {c j : ℕ} (m l : ℕ) (hj : j ≤ c) :
    2*J m j + (2*(m+c)*l + D m j (c-j)) = D m (m+c) (j+l) := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [Nat.add_sub_cancel_left]
  unfold J D
  ring

end Narayana
