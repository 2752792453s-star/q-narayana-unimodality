module

public import Narayana.Strict

@[expose] public section

/-!
Reverse direction for the original array checker. We transport coefficient
statements back to the precise arrays used by the program, including the
exceptional equality. No execution of a batch is needed.
-/
namespace Narayana.Check

private theorem tests_of_sharp {m a b : ℕ} {v : Buffer}
    (hv : Stores (P m a b) (D m a b) v) (h : Sharp m a b) :
    every (fun i => valid m a b i (read v i)) v.size = true := by
  apply (every_iff _ _).mpr
  intro i hi
  rw [hv.1] at hi
  rw [hv.2 i hi]
  have hs := h i (by omega)
  unfold valid
  split
  · rename_i he
    simp only [Bool.and_eq_true, beq_iff_eq] at he
    exact beq_iff_eq.mpr (hs.1 (by unfold Exceptional; tauto))
  · rename_i he
    simp only [Bool.and_eq_true, beq_iff_eq] at he
    exact decide_eq_true (hs.2 (by unfold Exceptional; tauto))

private theorem row_of_sharp {m a b left : ℕ} {old : Buffer}
    (ho : Stores (P m a b) (D m a b) old)
    (h : ∀ j, b < j → j ≤ b+left → Sharp m a j) :
    row m a b left old = true := by
  induction left generalizing b old with
  | zero => rfl
  | succ u ih =>
    have hv := advance_ok ho
    rw [row, Bool.and_eq_true]
    exact ⟨tests_of_sharp hv (h _ (by omega) (by omega)),
      ih hv (fun j hj hj' => h j (by omega) (by omega))⟩

theorem block_of_strict {m low count : ℕ}
    (hm : 1 ≤ m) (h : StrictAt m) :
    block m low count = true := by
  unfold block
  apply (every_iff _ _).mpr
  intro j _
  have h₀ : Stores (P m (low+j) 0) (D m (low+j) 0) (base m m) := by
    simpa only [P_edge,D,mul_zero] using base_stores hm
  exact row_of_sharp h₀ fun b hb hba => h _ b (le_trans hb (by simpa using hba)) hb

theorem batch_of_strict_range {lo len : ℕ} (hl : 1 ≤ lo)
    (h : ∀ m, lo ≤ m → m < lo+len → StrictAt m) :
    batch lo len = true := by
  unfold batch
  apply (every_iff _ _).mpr
  intro j hj
  exact block_of_strict (by omega) (h (lo+j) (by omega) (by omega))

theorem batch_from_strict (h : ∀ m, 1 ≤ m → StrictAt m) : batch 1 239 = true :=
  batch_of_strict_range le_rfl fun m hm _ => h m hm

end Narayana.Check
