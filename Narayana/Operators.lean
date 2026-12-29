module

public import Narayana.Grades
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

/-!
An elementary raising/lowering pair on functions of finite subsets. Each
matrix entry moves a single particle by one site if the target is empty.
We work over ℚ and prove injectivity using the commutator, without an
external theorem on representations or on Gaussian polynomials.
-/
noncomputable section
namespace Narayana
open Finset
namespace Ladder

abbrev Vec := State → ℚ
abbrev Op := Vec →ₗ[ℚ] Vec

def hop (i j : ℕ) : Op where
  toFun f s := if i ∈ s ∧ j ∉ s then f (insert j (s.erase i)) else 0
  map_add' f g := by ext s; simp only [Pi.add_apply]; split <;> simp
  map_smul' c f := by ext s; simp only [RingHom.id_apply,Pi.smul_apply]; split <;> simp

theorem hop_apply (i j : ℕ) (f : Vec) (s : State) :
    hop i j f s = if i ∈ s ∧ j ∉ s then f (insert j (s.erase i)) else 0 := rfl

theorem disjoint_hops {a b c d : ℕ} (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (f : Vec) (s : State) :
    hop a b (hop c d f) s = hop c d (hop a b f) s := by
  have e : insert d ((insert b (s.erase a)).erase c) =
      insert b ((insert d (s.erase c)).erase a) := by
    ext i
    simp only [mem_insert,mem_erase]
    grind
  simp only [hop_apply,e,mem_insert,mem_erase]
  split_ifs <;> first | rfl | grind

theorem hop_comm {i j : ℕ} (hne : i ≠ j) (f : Vec) (s : State) :
    hop i (i+1) (hop (j+1) j f) s = hop (j+1) j (hop i (i+1) f) s := by
  by_cases h : i=j+1
  · subst i; simp [hop_apply]
  by_cases g : i+1=j
  · subst j; simp [hop_apply]
  exact disjoint_hops h hne (by omega) g f s

theorem hop_return {i j : ℕ} (ne : i ≠ j) (f : Vec) (s : State) :
    hop i j (hop j i f) s = if i ∈ s ∧ j ∉ s then f s else 0 := by
  rw [hop_apply]
  split
  · rename_i h
    rw [hop_apply, ite_eq_left,erase_insert,insert_erase h.1]
    · exact fun he => h.2 (mem_of_mem_erase he)
    · simp [ne]
  · rfl

def bit (s : State) (i : ℕ) : ℚ := if i ∈ s then 1 else 0

theorem hop_diag (i : ℕ) (f : Vec) (s : State) :
    hop i (i+1) (hop (i+1) i f) s - hop (i+1) i (hop i (i+1) f) s =
    (bit s i - bit s (i+1)) * f s := by
  rw [hop_return (by omega), hop_return (by omega)]
  by_cases hi : i ∈ s <;> by_cases hj : i+1 ∈ s <;> simp [bit,hi,hj]

def w (n i : ℕ) : ℚ := (i : ℚ) * ((n : ℚ) - i)
def L (n : ℕ) : Op := ∑ i ∈ range n, hop i (i+1)
def R (n : ℕ) : Op := ∑ i ∈ range n, w n (i+1) • hop (i+1) i

theorem L_apply (n : ℕ) (f : Vec) (s : State) :
    L n f s = ∑ i ∈ range n, hop i (i+1) f s := by
  simp [L,LinearMap.sum_apply,Finset.sum_apply]

theorem R_apply (n : ℕ) (f : Vec) (s : State) :
    R n f s = ∑ i ∈ range n, w n (i+1) * hop (i+1) i f s := by
  simp [R,LinearMap.sum_apply,Finset.sum_apply]

theorem hopR_comm (n j : ℕ) (hj : j ∈ range n) (f : Vec) (s : State) :
    L n (hop (j+1) j f) s - hop (j+1) j (L n f) s = (bit s j-bit s (j+1)) * f s := by
  unfold L
  simp only [LinearMap.sum_apply,map_sum,Finset.sum_apply,← Finset.sum_sub_distrib]
  rw [sum_eq_single_of_mem j hj]
  · exact hop_diag _ _ _
  · intro i _ hne; exact sub_eq_zero.mpr (hop_comm hne f s)

theorem commute (n : ℕ) (f : Vec) (s : State) :
    L n (R n f) s - R n (L n f) s =
      (∑ i ∈ range n, w n (i+1) * (bit s i-bit s (i+1))) * f s := by
  unfold R
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,
    Finset.sum_apply, Pi.smul_apply,smul_eq_mul,← Finset.sum_sub_distrib,Finset.sum_mul]
  refine sum_congr rfl fun j hj => ?_
  rw [← mul_sub,hopR_comm n j hj,mul_assoc]

end Ladder
end Narayana
