module

public import Narayana.Operators

@[expose] public section

/-! Evaluation of the commutator on each grade. -/
noncomputable section
namespace Narayana
open Finset
namespace Ladder

def level (n a t : ℕ) : ℚ := ((n:ℚ)-1)*a-2*t

theorem weighted_sum {n : ℕ} {s : State} (hs : s ⊆ range n) :
    (∑ i ∈ range n, w n (i+1)*(bit s i - bit s (i+1))) =
    level n s.card (wt s) := by
  let g := fun i => w n i * bit s i
  have hz : g n = 0 := by simp [g,w]
  have hz' : g 0 = 0 := by simp [g,w]
  calc
    _ = ∑ i ∈ range n, ((((n:ℚ)-1)-2*i)*bit s i + (g i-g (i+1))) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold g w
      push_cast
      ring
    _ = ∑ i ∈ range n, (((n:ℚ)-1)-2*i)*bit s i := by
      rw [sum_add_distrib, sum_range_sub',hz,hz',sub_self,add_zero]
    _ = ∑ i ∈ s, (((n:ℚ)-1)-2*i) := by
      simp only [bit,mul_ite,mul_one,mul_zero,← sum_filter]
      rw [show {i ∈ range n | i ∈ s} = s by ext i; simp; exact fun h => mem_range.mp (hs h)]
    _ = _ := by
      unfold level wt
      rw [sum_sub_distrib,sum_const,← Finset.mul_sum,nsmul_eq_mul]
      push_cast
      ring

/-- Support is contained in a single weight space. -/
def On (n a t : ℕ) (f : Vec) := ∀ s, f s ≠ 0 → s ∈ grade n a t

variable {n a t : ℕ} {f : Vec}

theorem On.bracket (h : On n a t f) :
    L n (R n f) - R n (L n f) = level n a t • f := by
  funext s
  rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,commute]
  by_cases e : f s = 0
  · rw [e,mul_zero,mul_zero]
  obtain ⟨hs,ha,ht⟩ := mem_grade.mp (h s e)
  rw [weighted_sum hs,ha,ht]

theorem On.hop {i j : ℕ} {s : State} (h : On n a t f) (hi : i < n)
    (hne : hop i j f s ≠ 0) :
    s ⊆ range n ∧ s.card = a ∧ wt s + j = t+i := by
  rw [hop_apply] at hne
  split at hne
  · rename_i cond
    obtain ⟨hc,hd⟩ := cond
    obtain ⟨hs,ha,ht⟩ := mem_grade.mp (h _ hne)
    have hj : j ∉ s.erase i := fun mem => hd (mem_of_mem_erase mem)
    have hcard := card_pos.mpr (show s.Nonempty from ⟨i,hc⟩)
    rw [card_insert_of_notMem hj, card_erase_of_mem hc] at ha
    unfold wt at ht ⊢
    rw [sum_insert hj] at ht
    have e : (∑ x ∈ s.erase i, x) + i = ∑ x ∈ s, x := s.sum_erase_add (fun x => x) hc
    refine ⟨?_,by omega,by omega⟩
    intro u hu
    by_cases eq : u=i
    · subst u; exact mem_range.mpr hi
    exact hs (mem_insert_of_mem (mem_erase.mpr ⟨eq,hu⟩))
  · contradiction

theorem On.lower_info (h : On n a t f) {s : State} (hne : L n f s ≠ 0) :
    s ⊆ range n ∧ s.card = a ∧ wt s + 1 = t := by
  rw [L_apply] at hne
  obtain ⟨i,hi,hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨hs,ha,he⟩ := h.hop (mem_range.mp hi) hc
  exact ⟨hs,ha,by omega⟩

theorem On.lower (h : On n a (t+1) f) : On n a t (L n f) := by
  intro s he
  obtain ⟨hs,ha,ht⟩ := h.lower_info he
  exact mem_grade.mpr ⟨hs,ha,by omega⟩

theorem On.raise (h : On n a t f) : On n a (t+1) (R n f) := by
  intro s he
  rw [R_apply] at he
  obtain ⟨i,hi,hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
  have hi' := mem_range.mp hi
  have hn : i+1 < n := by
    by_contra e
    have hw : w n (i+1) = 0 := by rw [show i+1=n by omega]; simp [w]
    rw [hw,zero_mul] at hc
    contradiction
  obtain ⟨hs,ha,ht⟩ := h.hop (j:=i) hn (right_ne_zero_of_mul hc)
  exact mem_grade.mpr ⟨hs,ha,by omega⟩

end Ladder
end Narayana
