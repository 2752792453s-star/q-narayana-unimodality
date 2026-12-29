module

public import Narayana.Corners
public import Narayana.Checking

@[expose] public section

/-! Transfer strict first differences from the first or last summand. -/
noncomputable section
namespace Narayana
open Finset Polynomial

theorem square_long {a b m i : ℕ} (hm : 8 ≤ m) (hpos : 1 ≤ a*b)
    (hgap : a*b+3 ≤ m*m) (hi : 2*i ≤ m*m+a*b) :
    0 < delta (G a b * G m m) i := by
  rw [mul_comm]
  exact (G_hill _ _).product_strict (G_hill _ _) (by simp [G_const]) (by simp [G_const])
    (by omega) hpos (G_strong m m hm hm) (by intro; omega) hi

theorem wing_strict {m a b i : ℕ} (hm : 8 ≤ m) (hb : 1 ≤ b) (hba : b ≤ a) (ha : a < m)
    (ht : ∀ j, j ≤ b → Hill (T m j) (TD m j)) (hi : 2*i ≤ m*m+a*b) :
    0 < delta (P m a b) i := by
  rw [P_vand m hba,diag,delta_sum]
  refine Finset.sum_pos' (fun j hj => v_weak hba (Nat.le_of_lt_succ (mem_range.mp hj))
    (ht j (by rw [mem_range] at hj; omega)) hi) ⟨0,mem_range.mpr (by omega),?_⟩
  simp only [vTerm,J,zero_mul,pow_zero,one_mul,Nat.add_zero,mul_zero,G_zero,T_edge,Nat.sub_zero]
  refine square_long hm (Nat.mul_le_mul (by omega : 1 ≤ a) hb) ?_ hi
  have h : (a+1)*(b+1) ≤ m*m := Nat.mul_le_mul ha (by omega)
  nlinarith

theorem broad {a b m i : ℕ} (ha : 64 ≤ a) (hm : 1 ≤ m) (hb : 8 ≤ b)
    (hi : 2*i ≤ D m a b) : 0 < delta (G (2*a) b * G m m) i := by
  unfold D at hi
  have big : 128*8 ≤ 2*a*b := Nat.mul_le_mul (by omega : 128 ≤ 2*a) hb
  have hs := G_strong (2*a) b (by omega) hb
  have hm8 : 2*a*b ≤ m*m+2 → 8 ≤ m := by
    intro h
    by_contra hn
    have := Nat.mul_self_le_mul_self (show m ≤ 7 by omega)
    omega
  rcases le_total (m*m) (2*a*b) with h|h
  · exact (G_hill _ _).product_strict (G_hill _ _) (by simp [G_const]) (by simp [G_const])
      h (Nat.mul_le_mul hm hm) hs
      (fun e => ⟨by omega,G_strong _ _ (hm8 e.le) (hm8 e.le)⟩) (by omega)
  · rw [mul_comm]
    exact (G_hill _ _).product_strict (G_hill _ _) (by simp [G_const]) (by simp [G_const])
      h (by omega) (G_strong _ _ (hm8 (by omega)) (hm8 (by omega)))
      (fun _ => ⟨by omega,hs⟩) hi

theorem pf_pos {m c b i j : ℕ} (h : AllAt m) (hi : 2*i ≤ D m (m+c) b)
    (hj : j ≤ b) (ht : 0 < delta (pfTerm m c (B m c) j (b-j)) i) :
    0 < delta (P m (m+c) b) i := by
  rw [P_pfaff,diag,delta_sum]
  refine Finset.sum_pos' ?_ ⟨j,mem_range.mpr (by omega),ht⟩
  intro l hl
  have hh := pf_summand m c l (b-l) (fun _ => h _ _)
  rw [Nat.add_sub_of_le (show l ≤ b by rw [mem_range] at hl; omega)] at hh
  exact hh.up _ hi

theorem pf_first {m c b i : ℕ} (h : AllAt m) (hi : 2*i ≤ D m (m+c) b)
    (ht : 0 < delta (G (2*(m+c)) b * G m m) i) : 0 < delta (P m (m+c) b) i := by
  apply pf_pos h hi (Nat.zero_le b)
  simp only [pfTerm,J,B,zero_mul,pow_zero,one_mul,Nat.zero_le,ite_true,Nat.sub_zero]
  rw [P_swap m 0 c,P_edge]
  exact ht

theorem pf_last {m c b i : ℕ} (h : AllAt m) (hi : 2*i ≤ D m (m+c) b)
    (ha : 64 ≤ m+c) (hbc : b ≤ c) (hj : J m b ≤ i) (hsmall : Sharp m b (c-b)) :
    0 < delta (P m (m+c) b) i := by
  apply pf_pos h hi (le_refl b)
  simp only [pfTerm,B,ite_eq_left hbc,Nat.sub_self,G_right,one_mul,delta_shift,ite_eq_left hj]
  have he := pf_center m 0 hbc
  simp only [mul_zero,Nat.add_zero,zero_add] at he
  exact (hsmall (i-J m b) (by omega)).2 (by unfold Exceptional; omega)

end Narayana
