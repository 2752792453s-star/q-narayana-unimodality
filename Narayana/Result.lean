module

public import Narayana.Direct
public import Narayana.KernelCases

@[expose] public section

/-! Statements in the original parameters. No division in a
field of rational functions is used in the statement or the proof. -/
noncomputable section
namespace Narayana

theorem original_identify {n m k : ℕ} {p : Poly}
    (hm : m ≤ n) (hk : k ≤ n-m) (h : Original n m k p) : p = P m k (n-m-k) := by
  have he := (original_iff m k (n-m-k) p).mp (by
    rw [show m+k+(n-m-k) = n by omega]
    exact h)
  exact he.unique (P_spec _ _ _)

theorem degree_and_mirror {n m k : ℕ} {p : Poly}
    (hm : m ≤ n) (hk : k ≤ n-m) (h : Original n m k p) :
    p.natDegree = m*m + 2*k*(n-m-k) ∧
    ∀ i j : ℕ, i+j = p.natDegree → p.coeff i = p.coeff j := by
  rw [original_identify hm hk h,P_degree]
  exact ⟨rfl,(P_shape _ _ _).mirror⟩

theorem odd_peak {n m k : ℕ} {p : Poly}
    (hm : m ≤ n) (hk : k ≤ n-m) (h : Original n m k p)
    (ho : p.natDegree % 2 = 1) :
    p.coeff (p.natDegree/2) = p.coeff (p.natDegree/2+1) :=
  (degree_and_mirror hm hk h).2 _ _ (by omega)

/-- For positive interior parameters the step j → j+1 is strict
on the left, with exactly the indicated exceptional step. -/
def StrictStatement : Prop := ∀ (n m k : ℕ) (p : Poly), m ≤ n → k < n-m →
    0 < m → 0 < k → Original n m k p → ∀ j : ℕ, j+1 ≤ p.natDegree/2 →
    if n = 5 ∧ m = 3 ∧ k = 1 ∧ j = 4
    then p.coeff j = p.coeff (j+1)
    else p.coeff j < p.coeff (j+1)

theorem strict_to_original (hs : ∀ m, 1 ≤ m → StrictAt m) : StrictStatement := by
  intro n m k p hm hk hm' hk' h j hj
  rw [original_identify hm hk.le h] at hj ⊢
  rw [P_degree] at hj
  have hx := hs m hm' k (n-m-k) hk' (by omega) (j+1) (by omega)
  simp only [Exceptional,delta_succ] at hx
  split
  · exact (sub_eq_zero.mp (hx.1 (by omega))).symm
  exact sub_pos.mp (hx.2 (by omega))

theorem complete_reduction (hc : Word.series 1 107 = true) :
    Conjecture1 ∧ StrictStatement :=
  ⟨conjecture_of_strict (strict_of_series hc),strict_to_original (strict_of_series hc)⟩

end Narayana
