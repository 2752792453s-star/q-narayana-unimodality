module

public import Narayana.Basic

@[expose] public section

/-!
A diagonal telescoping lemma.  Both positive expansions are verified
by checking a polynomial identity on adjacent entries of a triangular
array. There is no appeal to a hypergeometric summation oracle.
-/
noncomputable section
namespace Narayana
open Polynomial Finset

def lo (m b : ℕ) : Poly := d b * d (m+b)
def hi (m a b : ℕ) : Poly := d (a+b) * d (m+a+b)

theorem bot_succ (m a b : ℕ) : bot m a (b+1) = bot m a b * lo m (b+1) := by
  unfold bot lo
  rw [← Nat.add_assoc m b 1, fac_succ (m+b), fac_succ b]
  ring

theorem top_succ (m a b : ℕ) : top m a (b+1) = top m a b * hi m a (b+1) := by
  unfold top hi
  rw [← Nat.add_assoc a b 1, ← Nat.add_assoc (m+a) b 1, fac_succ (a+b), fac_succ (m+a+b)]
  ring

/-- This is also the polynomial recurrence used in the finite check. -/
theorem spec_step {m a b : ℕ} {p r : Poly} (hp : Spec m a b p) :
    Spec m a (b+1) r ↔ lo m (b+1) * r = hi m a (b+1) * p := by
  unfold Spec at *
  rw [bot_succ, top_succ, ← hp, show r * (bot m a b * lo m (b+1)) =
      (lo m (b+1) * r) * bot m a b by ring,
      show p * bot m a b * hi m a (b+1) = (hi m a (b+1) * p) * bot m a b by ring]
  exact ⟨mul_right_cancel₀ (bot_ne m a b),fun h => congrArg (· * bot m a b) h⟩

theorem G_step (a b : ℕ) : d (b+1) * G a (b+1) = d (a+b+1) * G a b := by
  apply mul_right_cancel₀ (mul_ne_zero (fac_ne a) (fac_ne b))
  calc
    _ = G a (b+1) * (fac a * fac (b+1)) := by rw [fac_succ b]; ring
    _ = _ := by
      rw [G_fac, ← Nat.add_assoc, fac_succ (a+b), mul_assoc, G_fac, mul_comm]

theorem G_side (a b : ℕ) : d (a+1) * G (a+1) b = d (a+b+1) * G a b := by
  rw [G_symm, G_step, Nat.add_comm b a, G_symm b a]

def diag (W : ℕ → ℕ → Poly) (b : ℕ) : Poly :=
  ∑ j ∈ range (b+1), W j (b-j)

theorem lo_split (m j t : ℕ) :
    lo m (j+t) = d t * d (m+2*j+t) + X^t * lo m j := by
  unfold lo d
  rw [two_mul, pow_add (X : Poly) j t, pow_add _ m (j+t), pow_add _ (m+(j+j)) t,
      pow_add _ m (j+j), pow_add _ m j, pow_add _ j j, pow_add _ j t]
  ring

def LocalStep (m a : ℕ) (W : ℕ → ℕ → Poly) (j l : ℕ) : Prop :=
  d (l+1) * d (m+2*j+(l+1)) * W j (l+1) + X^l * lo m (j+1) * W (j+1) l =
    hi m a (j+(l+1)) * W j l

theorem diag_step (m a : ℕ) (W : ℕ → ℕ → Poly) (b : ℕ)
    (h : ∀ j l, j+l=b → LocalStep m a W j l) :
    lo m (b+1) * diag W (b+1) = hi m a (b+1) * diag W b := by
  let f (j : ℕ) := X^(b+1-j) * lo m j * W j (b+1-j)
  have e : ∀ j ∈ range (b+1),
      lo m (b+1) * W j (b+1-j) - hi m a (b+1) * W j (b-j) = f j - f (j+1) := by
    intro j hj
    rw [mem_range] at hj
    let l := b-j
    have h₁ : b+1-j = l+1 := by unfold l; omega
    have h₂ : b+1-(j+1) = l := by unfold l; omega
    have h₃ : j+(l+1) = b+1 := by unfold l; omega
    have e' := h j l (by unfold l; omega)
    unfold LocalStep at e'
    rw [h₃] at e'
    have s := lo_split m j (l+1)
    rw [h₃] at s
    unfold f
    rw [h₁,h₂,s]
    change _ - hi m a (b+1) * W j l = _
    rw [← e']
    ring
  have ts := Finset.sum_congr rfl e
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_range_sub'] at ts
  have fz : f 0 = 0 := by simp [f,lo]
  have fb : f (b+1) = lo m (b+1) * W (b+1) 0 := by simp [f]
  rw [fz, fb] at ts
  unfold diag
  rw [sum_range_succ _ (b+1), Nat.sub_self, mul_add]
  exact eq_of_sub_eq_zero (by linear_combination ts)

theorem diag_spec (m a : ℕ) (W : ℕ → ℕ → Poly) (b : ℕ)
    (hz : W 0 0 = G m m) (h : ∀ j l, j+l<b → LocalStep m a W j l) :
    Spec m a b (diag W b) := by
  induction b with
  | zero => simpa [diag,hz] using spec_edge m a
  | succ b ih =>
    exact (spec_step (ih fun j l hj => h j l (by omega))).mpr
      (diag_step m a W b (fun j l hj => h j l (by omega)))

end Narayana
