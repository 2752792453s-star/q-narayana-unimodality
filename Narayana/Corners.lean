module

public import Narayana.PakPanova
public import Narayana.Reduction

@[expose] public section

/-!
Strictness near the bottom of a long, narrow rectangle.
Here the primitive product gives a short replacement for expanding
the truncated partition series.
-/
noncomputable section
namespace Narayana

theorem G_two_step {b : ℕ} (hb : 2 ≤ b) : 0 < delta (G 2 b) 2 := by
  have h := smallStrong_ok (a:=2) (b:=2) (by decide +kernel) 2 le_rfl (by decide)
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le hb
  rw [G_symm]
  exact Prim.positive_add (a:=2) (c:=c) (k:=2) (l:=0) (by decide) (by omega) h
    (by simp [G_const])

theorem G_even {a b i : ℕ} (hb : 2 ≤ b) (hi : i ≤ a) :
    0 < delta (G (2*a) b) (2*i) := by
  induction i generalizing a with
  | zero => simp [G_const]
  | succ i ih =>
    cases a with
    | zero => omega
    | succ a =>
      rw [Nat.mul_succ,Nat.mul_succ]
      apply Prim.positive_add _ _ (ih (by omega)) (G_two_step hb)
      · exact le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 (show i ≤ a by omega)))
          (by nlinarith)
      · omega

theorem corner {a b m i : ℕ} (hm : 1 ≤ m) (hb : 2 ≤ b) (hi : i < 2*a) :
    0 < delta (G (2*a) b * G m m) i := by
  have hn : 2*a*2 ≤ 2*a*b := Nat.mul_le_mul_left _ hb
  have hm' : 1 ≤ m*m := Nat.mul_le_mul hm hm
  have hr : i = 2*(i/2) ∨ i = 2*(i/2)+1 := by omega
  exact (G_hill _ _).product_pos (G_hill _ _) (by omega) (i:=2*(i/2)) (j:=0)
    (by omega) (by omega) (G_even hb (by omega))
    (by simp [G_const]) (by unfold Rises; omega)

theorem before_last {a b m i : ℕ} (ha : 64 ≤ a) (hm : 1 ≤ m) (hm' : m ≤ a)
    (hb : 1 ≤ b) (hb' : b ≤ 7) (hi : i < J m b) :
    0 < delta (G (2*a) b * G m m) i := by
  unfold J at hi
  have hsmall : i ≤ 2*a*b := by
    have := Nat.mul_le_mul_left b (show b+m ≤ 2*a by omega)
    rw [Nat.mul_comm b (2*a)] at this
    omega
  by_cases h : b=1 ∨ 12 ≤ m
  · apply (G_hill _ _).product_start (G_hill _ _) (by simp [G_const]) (by simp [G_const]) hsmall
    rcases h with rfl|h
    · rw [one_mul] at hi
      nlinarith
    · have h₁ := Nat.mul_le_mul hb' (Nat.add_le_add_right hb' m)
      have h₂ : 7*(7+m) ≤ m*m := by nlinarith
      omega
  have h₁ := Nat.mul_le_mul hb' (show b+m ≤ 18 by omega)
  exact corner hm (by omega) (by omega)

end Narayana
