module

public import Narayana.Reduction
public import Narayana.Steps
public import Narayana.Batch

@[expose] public section

/-! Semantic correctness of the finite certificate, independent of its
evaluation. The only allowed extra plateau is checked for *equality*,
not merely skipped. -/
namespace Narayana

def Exceptional (m a b i : ℕ) : Prop := m=3 ∧ a=1 ∧ b=1 ∧ i=5

def Sharp (m a b : ℕ) : Prop := ∀ i, 2*i ≤ D m a b →
  (Exceptional m a b i → delta (P m a b) i = 0) ∧
  (¬ Exceptional m a b i → 0 < delta (P m a b) i)

theorem Sharp.good {m a b : ℕ} (h : Sharp m a b) : Good m a b := by
  refine ⟨P_shape _ _ _, ?_⟩
  intro i hi
  by_cases e : Exceptional m a b i
  · exact ((h i hi).1 e).ge
  · exact ((h i hi).2 e).le

theorem Sharp.swap {m a b : ℕ} (h : Sharp m a b) : Sharp m b a := by
  intro i hi
  rw [show D m b a = D m a b by unfold D; ring] at hi
  rw [P_swap m b a, show Exceptional m b a i ↔ Exceptional m a b i by
      unfold Exceptional; tauto]
  exact h i hi

namespace Check
theorem valid_ok {m a b i : ℕ} {v : ℤ} (h : valid m a b i v = true) :
    (Exceptional m a b i → v = 0) ∧ (¬Exceptional m a b i → 0 < v) := by
  unfold valid at h
  split at h
  · rename_i hc
    have he : Exceptional m a b i := by
      simp only [Bool.and_eq_true,beq_iff_eq] at hc
      unfold Exceptional; tauto
    exact ⟨fun _ => eq_of_beq h,fun e => (e he).elim⟩
  · rename_i hc
    have he : ¬ Exceptional m a b i := by
      simp only [Bool.and_eq_true,beq_iff_eq] at hc
      unfold Exceptional; tauto
    exact ⟨fun e => (he e).elim,fun _ => of_decide_eq_true h⟩

theorem tests_ok {m a b : ℕ} {v : Buffer} (hv : Stores (P m a b) (D m a b) v)
    (h : every (fun i => valid m a b i (read v i)) v.size = true) : Sharp m a b := by
  intro i hi
  have e := (every_iff _ _).mp h i (by rw [hv.1]; omega)
  rw [hv.2 _ (by omega)] at e
  exact valid_ok e

theorem row_ok {m a b left : ℕ} {old : Buffer}
    (ho : Stores (P m a b) (D m a b) old) (h : row m a b left old = true) :
    ∀ j, b < j → j ≤ b+left → Sharp m a j := by
  induction left generalizing b old with
  | zero => intro j h₁ h₂; omega
  | succ u ih =>
    simp only [row, Bool.and_eq_true] at h
    have hv := advance_ok ho
    intro j h₁ h₂
    by_cases e : j=b+1
    · subst j; exact tests_ok hv h.1
    exact ih hv h.2 j (by omega) (by omega)

theorem block_ok {m low count : ℕ} (hm : 0 < m) (h : block m low count = true)
    (a b : ℕ) (hl : low ≤ a) (ha : a < low+count) (hb : 0 < b) (hba : b ≤ a) :
    Sharp m a b := by
  unfold block at h
  have hr := (every_iff _ _).mp h (a-low) (by omega)
  rw [Nat.add_sub_of_le hl] at hr
  have h0 : Stores (P m a 0) (D m a 0) (base m m) := by
    simpa only [P_edge,D,mul_zero] using base_stores hm
  exact row_ok h0 hr _ hb (by omega)

theorem core_ok {m : ℕ} (hm : 0 < m) (h : core m = true) :
    CoreAt m := fun a b hb hba ha => (block_ok hm h a b (by omega) (by omega) hb hba).good

theorem batch_ok {lo len m a b : ℕ} (h : batch lo len = true)
    (h₁ : lo ≤ m) (h₂ : m < lo+len) (hm : 0 < m)
    (ha : a ≤ limit m) (hb : 0 < b) (hba : b ≤ a) : Sharp m a b := by
  unfold batch at h
  have ht := (every_iff _ _).mp h (m-lo) (by omega)
  rw [Nat.add_sub_of_le h₁] at ht
  exact block_ok hm ht _ _ (by omega) (by omega) hb hba

theorem batch_finite (h : batch 1 239 = true) : FiniteCore 240 := by
  intro m hm a b hb hba ha
  exact (batch_ok h (m:=m) (by omega) (by omega) (by omega)
    (by unfold limit; omega) hb hba).good

end Check
end Narayana
