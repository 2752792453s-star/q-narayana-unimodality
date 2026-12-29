module

public import Narayana.Pairing

@[expose] public section

noncomputable section
namespace Narayana.Arc
open Finset Real MeasureTheory
open scoped Topology

/-! Evaluation of the total mass and the bounds at the cut N=108. -/

def variance (N A B : ℝ) :=
  N/6*(1+A*B*(1+A+B)) + (1+2*A*B)/12

def vBase (m a b : ℕ) : ℝ :=
  (∑ j ∈ range m, ((first m a b j:ℝ)^2-(((j+1:ℕ):ℝ))^2)) +
  ∑ j ∈ range b, (((a+(j+1):ℕ):ℝ)^2-(((j+1:ℕ):ℝ))^2)

theorem squares (m n : ℕ) : (∑ j ∈ range n,
    (((m+(j+1):ℕ):ℝ)^2-(((j+1:ℕ):ℝ))^2)) =
    (n:ℝ)*m^2 + m*n*(n+1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih]; push_cast; ring

theorem vBase_eq (m a b : ℕ) (hb : b ≤ m) : vBase m a b =
    2*(m:ℝ)^3+(m:ℝ)^2+2*(a:ℝ)*b*(m+a+b+1) := by
  induction b with
  | zero =>
    have h : ∀ j, first m a 0 j = m+(j+1) := by simp [first]
    simp only [vBase,h,squares]
    push_cast
    ring
  | succ b ih =>
    have hh := ih (by omega)
    unfold vBase at hh ⊢
    rw [sum_range_succ (f:=fun j => ((a+(j+1):ℕ):ℝ)^2-(((j+1:ℕ):ℝ))^2)]
    have he : (∑ j ∈ range m, ((first m a (b+1) j:ℝ)^2-(((j+1:ℕ):ℝ))^2)) -
        (∑ j ∈ range m, ((first m a b j:ℝ)^2-(((j+1:ℕ):ℝ))^2)) =
        ((first m a (b+1) b:ℝ)^2-(((b+1:ℕ):ℝ))^2) -
        ((first m a b b:ℝ)^2-(((b+1:ℕ):ℝ))^2) := by
      rw [← sum_sub_distrib]
      apply sum_eq_single_of_mem b (mem_range.mpr hb)
      intro j _ hj
      have h : first m a (b+1) j = first m a b j := by unfold first; split_ifs <;> omega
      rw [h,sub_self]
    rw [show first m a (b+1) b = m+(b+1)+a by simp [first],
      show first m a b b=m+(b+1) by simp [first]] at he
    push_cast at he hh ⊢
    linear_combination hh + he

theorem variance_eq {m b : ℕ} (hm : 0 < m) (hb : b ≤ m) (a : ℕ) :
    (∑ i ∈ keys m b, (rightEnd m a b i ^ 2-leftEnd m i ^ 2)) / 12 =
      variance m ((a:ℝ)/m) ((b:ℝ)/m) := by
  have hh : (∑ i ∈ keys m b, (rightEnd m a b i ^ 2-leftEnd m i ^ 2)) = vBase m a b/(m:ℝ)^2 := by
    rw [keys,sum_disjSum,vBase,add_div,Finset.sum_div,Finset.sum_div]
    simp only [rightEnd,leftEnd,div_pow,sub_div]
  rw [hh,vBase_eq _ _ _ hb,variance]
  have hn : (m:ℝ) ≠ 0 := by positivity
  field_simp
  ring

structure Range (N A B d : ℝ) : Prop where
  big : 108 ≤ N
  a0 : 0 ≤ A
  a1 : A ≤ 1
  b0 : 0 ≤ B
  b1 : B ≤ 1
  near : 1 ≤ 2*N*d
  far : 2*d ≤ A*B*N

theorem in_range {m a b k : ℕ} (hm : 108 ≤ m) (hba : b ≤ a) (ha : a < m)
    (h₁ : m*m+a*b < 2*k) (h₂ : 2*k ≤ D m a b) :
    Range m ((a:ℝ)/m) ((b:ℝ)/m) (offset m (D m a b) k) := by
  have hn : 108 ≤ (m:ℝ) := by exact_mod_cast hm
  have hmp : 0 < (m:ℝ) := by linarith
  have hle : (2:ℝ)*k ≤ D m a b := by exact_mod_cast h₂
  refine ⟨hn,by positivity,?_,by positivity,?_,?_,?_⟩
  · rw [div_le_iff₀ hmp,one_mul]
    exact_mod_cast ha.le
  · rw [div_le_iff₀ hmp,one_mul]
    exact_mod_cast (hba.trans ha.le)
  · rw [offset,mul_div_cancel₀ _ (by positivity : 2*(m:ℝ) ≠ 0)]
    linarith
  · have h : (m:ℝ)*m+(a:ℝ)*b+1 ≤ 2*(k:ℝ) := by
      exact_mod_cast (show m*m+a*b+1 ≤ 2*k by omega)
    unfold offset D
    push_cast
    field_simp
    linarith

namespace Range
variable {N A B d : ℝ} (h : Range N A B d)
include h

theorem Npos : 0 < N := by linarith [h.big]
theorem dpos : 0 < d := pos_of_mul_pos_right (by linarith [h.near] : 0 < 2*N*d)
  (mul_nonneg (by norm_num) h.Npos.le)

theorem ab : 0 ≤ A*B ∧ A*B ≤ 1 :=
  ⟨mul_nonneg h.a0 h.b0,(mul_le_of_le_one_left h.b0 h.a1).trans h.b1⟩

theorem vlow : N/6 ≤ variance N A B := by
  unfold variance
  have hp : 0 < 1+A+B := by linarith [h.a0,h.b0]
  linarith [mul_nonneg (mul_nonneg h.Npos.le h.ab.1) hp.le,h.ab.1]

theorem v18 : 18 ≤ variance N A B := by linarith [h.vlow,h.big]

theorem vhigh : variance N A B / 2 ≤ N * (0.085+A*B/4) := by
  unfold variance
  have hb := mul_le_mul_of_nonneg_left (show 1+A+B ≤ 3 by linarith [h.a1,h.b1])
    (mul_nonneg h.Npos.le h.ab.1)
  linarith [h.ab.2,h.big]

theorem vupper : variance N A B / 2 ≤ 0.335*N := by
  linarith [h.vhigh,mul_le_mul_of_nonneg_left h.ab.2 h.Npos.le]

theorem vsaddle : d ≤ 0.75 * variance N A B := by
  have h₁ : A*B*(3-A-B) ≤ 1 := by
    have hA := mul_le_of_le_one_right h.b0 h.a1
    have hB := mul_le_of_le_one_right h.a0 h.b1
    nlinarith [mul_nonneg (sub_nonneg.mpr h.a1) (sub_nonneg.mpr h.b1),
      mul_nonneg (sub_nonneg.mpr h.a1) (sub_nonneg.mpr hB),
      mul_nonneg (sub_nonneg.mpr h.b1) (sub_nonneg.mpr hA)]
  unfold variance
  linarith [mul_le_mul_of_nonneg_left h₁ h.Npos.le,h.far,h.ab.1]

end Range

end Narayana.Arc
