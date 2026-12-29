module

public import Narayana.Checking

@[expose] public section

/-! These are genuine kernel computations, independent of the large native run.
Strong induction lifts finitely many tests to infinitely many rows. -/
namespace Narayana
open Check

theorem core_two : core 2 = true := by decide +kernel
theorem core_three : core 3 = true := by decide +kernel
theorem core_four : core 4 = true := by decide +kernel
theorem core_five : core 5 = true := by decide +kernel

theorem all_through_five {m : ℕ} (hm : m ≤ 5) : AllAt m := by
  by_cases hz : m ≤ 1
  · exact small_m _ hz
  apply (core_iff m).mpr
  apply core_ok (by omega)
  have h : m=2 ∨ m=3 ∨ m=4 ∨ m=5 := by omega
  rcases h with rfl|rfl|rfl|rfl
  · exact core_two
  · exact core_three
  · exact core_four
  · exact core_five

theorem original_through_five (n m k : ℕ) (hm : m ≤ n) (hk : k ≤ n-m) (ht : m ≤ 5) :
    Row n m k := original_result hm hk (all_through_five ht)

theorem four_sevens_array :
    advance 3 1 0 (base 3 3) = #[1,1,1,2,2,0] := by decide +kernel

theorem four_sevens :
    Original 5 3 1 (P 3 1 1) ∧
    (List.range 12).map (fun i => (P 3 1 1).coeff i) =
      [1,2,3,5,7,7,7,7,5,3,2,1] := by
  refine ⟨(original_iff 3 1 1 _).mpr (P_spec _ _ _),?_⟩
  have h : Stores (P 3 1 0) (D 3 1 0) (base 3 3) := by
    simpa only [P_edge,D,mul_zero] using base_stores (m:=3) (by decide)
  have hn := advance_ok h
  rw [four_sevens_array] at hn
  have hd : delta (P 3 1 1) = reflected #[1,1,1,2,2,0] 11 :=
    (hn.restore (P_shape _ _ _)).symm
  have e : (fun i => (P 3 1 1).coeff i) =
      fun i => ∑ j ∈ Finset.range (i+1), reflected #[1,1,1,2,2,0] 11 j := by
    funext i
    rw [← hd,sum_delta]
  rw [e]
  decide +kernel

end Narayana
