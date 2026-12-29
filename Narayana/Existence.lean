module

public import Narayana.Splitting

@[expose] public section

/-!
Unconditional polynomiality. Start from the edges, and alternate the
two Vandermonde expansions. In the recursive call the sum of the two
super Catalan parameters strictly drops.
-/
noncomputable section
namespace Narayana
open Polynomial Finset

def Nonneg (p : Poly) := ∀ i, 0 ≤ p.coeff i

theorem Nonneg.mul {p q : Poly} (hp : Nonneg p) (hq : Nonneg q) : Nonneg (p*q) := by
  intro i
  rw [coeff_mul]
  exact Finset.sum_nonneg fun k _ => mul_nonneg (hp k.1) (hq k.2)

theorem Nonneg.shift {p : Poly} (hp : Nonneg p) (r : ℕ) : Nonneg (X^r * p) := by
  intro i
  rw [coeff_X_pow_mul']
  split <;> [exact hp _; omega]

theorem nonneg_sum {s : Finset ℕ} {f : ℕ → Poly} (h : ∀ j ∈ s, Nonneg (f j)) :
    Nonneg (∑ j ∈ s, f j) := by
  intro i
  rw [finsetSum_coeff]
  exact Finset.sum_nonneg fun j hj => h j hj i

theorem G_nonneg (a b : ℕ) : Nonneg (G a b) := (G_shape a b).nn

def HasP (m a b : ℕ) := ∃ p, Spec m a b p ∧ Nonneg p
def HasT (m j : ℕ) := ∃ p, SuperSpec m j p ∧ Nonneg p

theorem makeP (m a b : ℕ) (h : ∀ j, j ≤ a → j ≤ b → HasT m j) : HasP m a b := by
  suffices aux : ∀ a b, b ≤ a → (∀ j, j ≤ a → j ≤ b → HasT m j) → HasP m a b by
    rcases le_total b a with hba | hab
    · exact aux a b hba h
    obtain ⟨p,hp,hn⟩ := aux b a hab (fun j hj hj' => h j hj' hj)
    exact ⟨p,hp.swap,hn⟩
  intro u v hv H
  have f : ∀ j, ∃ t, (j ≤ v → SuperSpec m j t) ∧ Nonneg t := by
    intro j
    by_cases e : j ≤ v
    · obtain ⟨p,he,hn⟩ := H j (by omega) e
      exact ⟨p,fun _ => he,hn⟩
    exact ⟨0,fun he => (e he).elim,fun _ => by simp⟩
  choose T ht hn using f
  refine ⟨_,v_spec m u v T hv ht, ?_⟩
  apply nonneg_sum
  intro j _
  exact ((G_nonneg _ _).mul ((G_nonneg _ _).mul (hn j))).shift _

theorem HasT.swap {a b : ℕ} (h : HasT a b) : HasT b a := by
  obtain ⟨p,hp,hn⟩ := h
  refine ⟨p,?_,hn⟩
  unfold SuperSpec at hp ⊢
  rw [mul_comm (fac b),Nat.add_comm b a,hp,mul_comm]

theorem makeT (m k : ℕ) (h : ∀ j, 2*j ≤ k → HasT m j) : HasT m (m+k) := by
  have e : ∀ i, ∃ p, (i ≤ k → Spec m i (k-i) p) ∧ Nonneg p := by
    intro i
    by_cases hi : i ≤ k
    · obtain ⟨p,hp,hn⟩ := makeP m i (k-i) fun j hj hj' => h j (by omega)
      exact ⟨p,fun _ => hp,hn⟩
    exact ⟨0,fun he => (hi he).elim,fun _ => by simp⟩
  choose B hb hn using e
  exact ⟨_,superSum_spec m k B hb,nonneg_sum fun i _ => (hn i).shift _⟩

theorem super_exists (a b : ℕ) : HasT a b := by
  suffices h : ∀ s u v, u+v=s → HasT u v from h _ a b rfl
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    have aux : ∀ m n, m+n=s → m ≤ n → HasT m n := by
      intro m n es hm
      by_cases hz : n = 0
      · subst n; exact ⟨_,super_edge _,G_nonneg _ _⟩
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
      exact makeT m k fun j hj => ih (m+j) (by omega) m j rfl
    intro u v he
    rcases le_total u v with h | h
    · exact aux u v he h
    · exact (aux v u (by omega) h).swap

theorem poly_exists (m a b : ℕ) : HasP m a b := makeP m a b fun _ _ _ => super_exists _ _

/-- Canonical q-m-Narayana polynomial. Choice is harmless by Spec.unique. -/
def P (m a b : ℕ) := Classical.choose (poly_exists m a b)
def T (m j : ℕ) := Classical.choose (super_exists m j)

theorem P_spec (m a b : ℕ) : Spec m a b (P m a b) := (Classical.choose_spec (poly_exists m a b)).1
theorem P_shape (m a b : ℕ) : Shape (P m a b) (D m a b) :=
  (P_spec _ _ _).shape (Classical.choose_spec (poly_exists m a b)).2
theorem T_spec (m j : ℕ) : SuperSpec m j (T m j) := (Classical.choose_spec (super_exists m j)).1
theorem T_nonneg (m j : ℕ) : Nonneg (T m j) := (Classical.choose_spec (super_exists m j)).2

theorem P_const (m a b : ℕ) : (P m a b).coeff 0 = 1 := (P_spec _ _ _).constant
theorem P_degree (m a b : ℕ) : (P m a b).natDegree = D m a b :=
  (P_shape _ _ _).exact_degree (by rw [P_const]; decide)

theorem P_swap (m a b : ℕ) : P m a b = P m b a :=
  (P_spec m a b).swap.unique (P_spec _ _ _)
theorem P_edge (m a : ℕ) : P m a 0 = G m m := (P_spec _ _ _).unique (spec_edge _ _)
theorem P_base (a b : ℕ) : P 0 a b = G a b * G a b := (P_spec _ _ _).unique (spec_base _ _)

theorem P_rec (m a b : ℕ) : lo m (b+1) * P m a (b+1) = hi m a (b+1) * P m a b :=
  (spec_step (P_spec m a b)).mp (P_spec _ _ _)

theorem P_vand {a b : ℕ} (m : ℕ) (h : b ≤ a) :
    P m a b = diag (vTerm m a (T m)) b :=
  (P_spec m a b).unique (v_spec m a b (T m) h (fun _ _ => T_spec _ _))

theorem T_edge (m : ℕ) : T m 0 = G m m := (T_spec _ _).unique (super_edge _)

theorem T_split (m k : ℕ) : T m (m+k) = superSum m k (fun j => P m j (k-j)) :=
  (T_spec _ _).unique (superSum_spec _ _ _ (fun _ _ => P_spec _ _ _))

def B (m c j : ℕ) := if j ≤ c then P m j (c-j) else 0

theorem B_spec (m c j : ℕ) : seed m c j (B m c j) := by
  unfold seed B
  split <;> [exact P_spec _ _ _; rfl]

theorem P_pfaff (m c b : ℕ) :
    P m (m+c) b = diag (pfTerm m c (B m c)) b :=
  (P_spec _ _ _).unique (pf_spec m c b (B m c) (B_spec m c))

end Narayana
