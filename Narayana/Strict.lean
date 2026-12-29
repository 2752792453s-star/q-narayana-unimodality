module

public import Narayana.StrictTerms

@[expose] public section

/-!
The stronger statement. The only allowed equality on the left (for
positive m,a,b) is the step from the fourth to the fifth degree at
m=3, a=b=1. The proof works at *fixed* m, so the finite check also
implies strictness for all n when 1 ≤ m < 240.
-/
noncomputable section
namespace Narayana

def StrictAt (m : ℕ) := ∀ a b, 1 ≤ a → 1 ≤ b → Sharp m a b

def StrictCore (m : ℕ) := ∀ a b, 1 ≤ b → b ≤ a → a < m → Sharp m a b

def SmallStrict (m : ℕ) := ∀ a b, 1 ≤ b → b ≤ a → a ≤ 63 → Sharp m a b

theorem strict_seed {m : ℕ} (h : StrictCore m) : AllAt m :=
  (core_iff m).mpr fun a b hb hba ha => (h a b hb hba ha).good

theorem pf_strict {m c b : ℕ} (h : AllAt m) (hm : 1 ≤ m) (ha : 64 ≤ m+c) (hb : 1 ≤ b)
    (ih : b < c → Sharp m b (c-b)) : Sharp m (m+c) b := by
  intro i hi
  refine ⟨by unfold Exceptional; omega,fun _ => ?_⟩
  by_cases hb8 : 8 ≤ b
  · exact pf_first h hi (broad ha hm hb8 hi)
  by_cases hgap : 2*(m+c)*b+3 ≤ m*m
  · apply pf_first h hi
    have big := Nat.mul_le_mul (show 128 ≤ 2*(m+c) by omega) hb
    have m8 : 8 ≤ m := by
      by_contra hn
      have := Nat.mul_self_le_mul_self (show m ≤ 7 by omega)
      omega
    exact square_long m8 (by omega) hgap hi
  by_cases hj : i < J m b
  · exact pf_first h hi (before_last ha hm (by omega) hb (by omega) hj)
  have hbc : b < c := by
    by_contra hn
    have h₁ := Nat.mul_le_mul_left (2*(m+c)) (show b ≤ 7 by omega)
    have h₂ : 57 ≤ m := by omega
    have h₃ : 57*m ≤ m*m := Nat.mul_le_mul_right _ h₂
    omega
  exact pf_last h hi ha hbc.le (by omega) (ih hbc)

theorem strict_expand {m : ℕ} (hm : 1 ≤ m) (hsmall : SmallStrict m) (hc : StrictCore m) :
    StrictAt m := by
  have h := strict_seed hc
  suffices aux : ∀ s a b, a+b=s → 1 ≤ a → 1 ≤ b → Sharp m a b from
    fun a b => aux _ a b rfl
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    have ord : ∀ a b, a+b=s → 1 ≤ b → b ≤ a → Sharp m a b := by
      intro a b he hb hba
      by_cases ha : a < m
      · exact hc a b hb hba ha
      by_cases ha' : a ≤ 63
      · exact hsmall a b hb hba ha'
      obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt ha)
      exact pf_strict h hm (by omega) hb (fun hbc => ih c (by omega) _ _ (by omega) hb (by omega))
    intro a b he ha hb
    rcases le_total b a with hba|hba
    · exact ord a b he hb hba
    · exact (ord b a (by omega) ha hba).swap

theorem strict_finite (hc : Check.batch 1 239 = true) {m : ℕ} (hm : 1 ≤ m) (hm' : m < 240) :
    StrictAt m := by
  apply strict_expand hm
  · intro a b hb hba ha
    exact Check.batch_ok hc hm (by omega) hm (by unfold Check.limit; omega) hb hba
  · intro a b hb hba ha
    exact Check.batch_ok hc hm (by omega) hm (by unfold Check.limit; omega) hb hba

theorem strict_large (hq : QinRange 240) (ht : Middle 240) {m : ℕ} (hm : 240 ≤ m) :
    StrictAt m := by
  have h : StrictCore m := by
    intro a b hb hba ha i hi
    refine ⟨by unfold Exceptional; omega,fun _ => ?_⟩
    by_cases hl : 2*i ≤ m*m+a*b
    · exact wing_strict (by omega) hb hba ha (fun j hj => hq m hm j (by omega)) hl
    · exact ht m a b i hm hb hba ha (by omega) hi
  exact strict_expand (by omega) (fun a b hb hba ha => h a b hb hba (by omega)) h

theorem strict_reduction (hc : Check.batch 1 239 = true) (hq : QinRange 240) (ht : Middle 240) :
    ∀ m, 1 ≤ m → StrictAt m := by
  intro m hm
  rcases lt_or_ge m 240 with h|h
  · exact strict_finite hc hm h
  · exact strict_large hq ht h

end Narayana
