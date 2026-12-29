module

public import Narayana.Tails
public import Narayana.Strict

@[expose] public section

/-! The analytic theorem of pages 4–9, with no assumptions about
super Catalan unimodality and no finite computation. -/
noncomputable section
namespace Narayana
open Arc

theorem middle108 : Middle 108 := by
  intro m a b k hm hb hba ha h₁ h₂
  have hr := in_range hm hba ha h₁ h₂
  have hM := pool_mix hb hba ha
  obtain ⟨u,p,he⟩ := saddle hr hM
  have ht := actual_tail hm hb hba ha hr p he
  have hH := pool_models hb hba ha
  have hi := contour_pos p hM hH he kernel_cont ht
  exact kernel_extract hr.Npos (center_axis _ _ _ u)
    (axis_pos (P_shape _ _ _) (by simp [P_const])) hi

theorem middle240 : Middle 240 :=
  fun m a b k hm => middle108 m a b k (by omega)

theorem large_from_Qin (hq : QinRange 240) {m : ℕ} (hm : 240 ≤ m) : StrictAt m :=
  strict_large hq middle240 hm

theorem from_checked_and_Qin (hc : Check.batch 1 239 = true) (hq : QinRange 240) :
    Conjecture1 := weak_reduction (Check.batch_finite hc) hq middle240

theorem strict_from_checked_and_Qin (hc : Check.batch 1 239 = true) (hq : QinRange 240) :
    ∀ m, 1 ≤ m → StrictAt m := strict_reduction hc hq middle240

end Narayana
