module

public import Narayana.Semigroup
public import Narayana.SmallBoxes

@[expose] public section

/-! Strict unimodality of Gaussian polynomials for both sides at least eight.
Only the first step (coefficients at 0 and 1) is excluded. -/
namespace Narayana

theorem Strong.flip {a b : ℕ} (h : Strong (G a b) (a*b)) : Strong (G b a) (b*a) := by
  rwa [G_symm b a,Nat.mul_comm b a]

theorem Strong.add_eight {a b : ℕ} (ha : 8 ≤ a) (hb : 8 ≤ b)
    (h₁ : Strong (G 8 b) (8*b)) (h₂ : Strong (G a b) (a*b)) :
    Strong (G (8+a) b) ((8+a)*b) := by
  intro k hmin hk
  rw [add_mul] at hk
  have hbig : 4 ≤ a*b := le_trans (show 4 ≤ 8*8 by decide) (Nat.mul_le_mul ha hb)
  by_cases h : k ≤ 4*b
  · simpa only [add_zero] using Prim.positive_add (k:=k) (l:=0) (a:=8) (c:=a) (b:=b)
      (by omega) (by omega) (h₁ k hmin (by omega)) (by simp [G_const])
  by_cases e : k = 4*b+1
  · have eq : k = 4*b-1+2 := by omega
    rw [eq]
    exact Prim.positive_add (by omega) (by omega)
      (h₁ _ (by omega) (by omega)) (h₂ _ (by omega) (by omega))
  · rw [show k = 4*b+(k-4*b) by omega]
    exact Prim.positive_add (by omega) (by omega)
      (h₁ _ (by omega) (by omega)) (h₂ _ (by omega) (by omega))

theorem G_strong (a b : ℕ) (ha : 8 ≤ a) (hb : 8 ≤ b) :
    Strong (G a b) (a*b) := by
  suffices aux : ∀ n a b, a+b=n → 8 ≤ a → 8 ≤ b → Strong (G a b) (a*b) from
    aux _ _ _ rfl ha hb
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro u v huv hu hv
    by_cases h : u < 16
    · by_cases t : v < 16
      · exact boxes_ok boxes_true hu h hv t
      obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le hv
      exact (Strong.add_eight (by omega) hu
        (ih (8+u) (by omega) _ _ rfl le_rfl hu)
        (ih (c+u) (by omega) _ _ rfl (by omega) hu)).flip
    · obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le hu
      exact Strong.add_eight (by omega) hv
        (ih (8+v) (by omega) _ _ rfl le_rfl hv)
        (ih (c+v) (by omega) _ _ rfl (by omega) hv)

end Narayana
