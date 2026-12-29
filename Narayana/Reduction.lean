module

public import Narayana.Existence
public import Narayana.Product
public import Narayana.Gaussian

@[expose] public section

/-!
Universal reduction. Weak unimodality is equivalent to the rectangular
core 0 < b ≤ a < m, for each fixed m. The core splits further at C₀
if the indicated portion of Qin's theorem is supplied.
-/
noncomputable section
namespace Narayana
open Polynomial Finset

def Good (m a b : ℕ) := Hill (P m a b) (D m a b)
def AllAt (m : ℕ) := ∀ a b, Good m a b
def CoreAt (m : ℕ) := ∀ a b, 0 < b → b ≤ a → a < m → Good m a b

theorem Good.swap {m a b : ℕ} (h : Good m a b) : Good m b a := by
  unfold Good
  rwa [P_swap m b a,show D m b a = D m a b by unfold D; ring]

theorem good_edge (m a : ℕ) : Good m a 0 := by
  unfold Good
  rw [P_edge]
  simpa [D] using G_hill m m

theorem good_base (a b : ℕ) : Good 0 a b := by
  unfold Good
  rw [P_base,show D 0 a b=a*b+a*b by unfold D; ring]
  exact (G_hill _ _).mul (G_hill _ _)

theorem hill_zero (N : ℕ) : Hill 0 N :=
  ⟨⟨by simp,by simp,by simp⟩,by simp [delta]⟩

theorem pf_summand (m c j l : ℕ) (h : j ≤ c → Good m j (c-j)) :
    Hill (pfTerm m c (B m c) j l) (D m (m+c) (j+l)) := by
  unfold pfTerm B
  split
  · rename_i hj
    rw [← pf_center m l hj]
    exact ((G_hill _ _).mul (show Hill _ _ from h hj)).shift _
  · rw [mul_zero,mul_zero]; exact hill_zero _

theorem pf_good (m c b : ℕ) (h : ∀ j, j ≤ c → Good m j (c-j)) :
    Good m (m+c) b := by
  unfold Good
  rw [P_pfaff,diag]
  apply hill_sum
  intro j hj
  have hh := pf_summand m c j (b-j) (h j)
  rw [Nat.add_sub_of_le (show j ≤ b by rw [mem_range] at hj; omega)] at hh
  exact hh

theorem core_iff (m : ℕ) : AllAt m ↔ CoreAt m := by
  refine ⟨fun h a b _ _ _ => h a b, ?_⟩
  intro core
  suffices aux : ∀ s a b, a+b=s → Good m a b from fun a b => aux _ a b rfl
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    have ordered : ∀ a b, a+b=s → b ≤ a → Good m a b := by
      intro a b hab hba
      by_cases hz : b=0
      · subst b; exact good_edge _ _
      by_cases ha : a < m
      · exact core a b (by omega) hba ha
      obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt ha)
      exact pf_good m c b fun j hj => ih c (by omega) _ _ (by omega)
    intro a b e
    rcases le_total b a with h | h
    · exact ordered a b e h
    · exact (ordered b a (by omega) h).swap

theorem small_m (m : ℕ) (h : m ≤ 1) : AllAt m :=
  (core_iff m).mpr (by intro a b _ _ _; omega)

/-- Statement in the n,m,k convention. Both sides of the peak are included. -/
def Row (n m k : ℕ) : Prop :=
  ∃ p : Poly, Original n m k p ∧
    (∀ q, Original n m k q → q = p) ∧
    (∀ i, 0 ≤ p.coeff i) ∧
    (MonotoneOn (fun i : ℕ => p.coeff i) (Set.Iic (p.natDegree/2)) ∧
     AntitoneOn (fun i : ℕ => p.coeff i) (Set.Ici (p.natDegree/2)))

def Conjecture1 := ∀ n m k : ℕ, m ≤ n → k ≤ n-m → Row n m k

theorem original_result {n m k : ℕ} (hm : m ≤ n) (hk : k ≤ n-m) (h : AllAt m) :
    Row n m k := by
  let b := n-m-k
  have hn : n = m+k+b := by unfold b; omega
  rw [hn]
  refine ⟨P m k b,(original_iff _ _ _ _).mpr (P_spec _ _ _),
    fun q hq => ((original_iff _ _ _ _).mp hq).unique (P_spec _ _ _), (P_shape _ _ _).nn, ?_⟩
  rw [P_degree]
  exact (show Hill _ _ from h k b).peak

theorem v_summand {m a j : ℕ} (l : ℕ) (hj : j ≤ a) (ht : Hill (T m j) (TD m j)) :
    Hill (vTerm m a (T m) j l) (m*m+a*(j+l)+j*(a+(j+l)+m)) := by
  unfold vTerm
  rw [← v_center m l hj]
  exact ((G_hill _ _).mul ((G_hill _ _).mul ht)).shift _

theorem v_weak {m a b i j : ℕ} (hba : b ≤ a) (hj : j ≤ b)
    (ht : Hill (T m j) (TD m j)) (hi : 2*i ≤ m*m+a*b) :
    0 ≤ delta (vTerm m a (T m) j (b-j)) i := by
  have t := v_summand (b-j) (hj.trans hba) ht
  rw [Nat.add_sub_of_le hj] at t
  exact t.up _ (by omega)

theorem wing {m a b i : ℕ} (hba : b ≤ a)
    (ht : ∀ j, j ≤ b → Hill (T m j) (TD m j)) (hi : 2*i ≤ m*m+a*b) :
    0 ≤ delta (P m a b) i := by
  rw [P_vand m hba,diag,delta_sum]
  refine Finset.sum_nonneg fun j hj => ?_
  rw [mem_range] at hj
  exact v_weak hba (by omega) (ht j (by omega)) hi

/-- External hypotheses, stated as propositions, never as new axioms. -/
def QinRange (cut : ℕ) : Prop := ∀ m, cut ≤ m → ∀ j, j < m → Hill (T m j) (TD m j)
def FiniteCore (cut : ℕ) : Prop := ∀ m, m < cut → CoreAt m
def Middle (cut : ℕ) : Prop := ∀ m a b i, cut ≤ m → 0 < b → b ≤ a → a < m →
    m*m+a*b < 2*i → 2*i ≤ D m a b → 0 < delta (P m a b) i

theorem weak_reduction {cut : ℕ} (hF : FiniteCore cut) (hQ : QinRange cut) (hM : Middle cut) :
    Conjecture1 := by
  intro n m k hm hk
  apply original_result hm hk
  apply (core_iff m).mpr
  by_cases h : m < cut
  · exact hF m h
  intro a b hb hba ha
  refine ⟨P_shape _ _ _, ?_⟩
  intro i hi
  by_cases he : 2*i ≤ m*m+a*b
  · exact wing hba (fun j hj => hQ m (by omega) j (by omega)) he
  exact (hM m a b i (by omega) hb hba ha (by omega) hi).le

end Narayana
