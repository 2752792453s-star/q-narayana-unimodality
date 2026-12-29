module

public import Narayana.WordChunks
public import Narayana.WordProof
public import Narayana.KernelCases
public import Narayana.Strict

@[expose] public section

namespace Narayana.Word

/-! Transfer a packed certificate to the original coefficient statement.
The one row omitted by the strict mask is proved separately in the kernel. -/

theorem one_ok {m a b : ℕ} (h : one m a = true) (hb : 1 ≤ b) (hba : b ≤ a) :
    Sharp m a b := by
  by_cases he : m=3 ∧ a=1
  · obtain ⟨rfl, rfl⟩ := he
    exact Check.block_ok (m := 3) (low := 1) (count := 2) (by decide)
      core_three 1 b (by decide) (by decide) hb hba
  exact one_regular he h hb hba

theorem slab_ok {m lo count a : ℕ} (hc : slab m lo count = true)
    (hl : lo ≤ a) (ha : a < lo+count) : one m a = true := by
  induction count with
  | zero => omega
  | succ n ih =>
    rw [slab, Bool.and_eq_true] at hc
    by_cases e : a = lo+n
    · rw [e]; exact hc.1
    exact ih hc.2 (by omega)

theorem series_slab {m len : ℕ} (hc : series 1 len = true) (hm : 1 ≤ m) (hm' : m ≤ len) :
    slab m 1 (max 63 (m-1)) = true := by
  induction len with
  | zero => omega
  | succ n ih =>
    rw [series, Bool.and_eq_true] at hc
    by_cases e : m = 1+n
    · rw [e]; exact hc.1
    exact ih hc.2 (by omega)

theorem series_ok {m a b len : ℕ} (hc : series 1 len = true)
    (hm : 1 ≤ m) (hm' : m ≤ len) (ha : a ≤ max 63 (m-1))
    (hb : 1 ≤ b) (hba : b ≤ a) : Sharp m a b :=
  one_ok (slab_ok (series_slab hc hm hm') (hb.trans hba) (by omega)) hb hba

theorem strict_ok {m len : ℕ} (hc : series 1 len = true) (hm : 1 ≤ m) (hm' : m ≤ len) :
    StrictAt m := by
  apply strict_expand hm
  · intro a b hb hba ha
    exact series_ok hc hm hm' (ha.trans (le_max_left _ _)) hb hba
  · intro a b hb hba ha
    exact series_ok hc hm hm' (by omega) hb hba

end Narayana.Word
