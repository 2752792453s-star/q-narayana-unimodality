module

public import Narayana.Symmetry
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section

/-! Gaussian coefficients as ranks of fixed-cardinality subsets, graded by sum. -/
noncomputable section
namespace Narayana
open Polynomial Finset

abbrev State := Finset ℕ
def wt (s : State) := ∑ i ∈ s, i
def grade (n a t : ℕ) : Finset State :=
  {s ∈ (range n).powersetCard a | wt s = t}
def tri (a : ℕ) := wt (range a)

theorem mem_grade {n a t : ℕ} {s : State} :
    s ∈ grade n a t ↔ s ⊆ range n ∧ s.card = a ∧ wt s = t := by
  simp [grade,mem_powersetCard,and_assoc]

theorem tri_succ (a : ℕ) : tri (a+1) = tri a + a := by
  unfold tri wt
  rw [sum_range_succ]

theorem tri_double (a : ℕ) : 2*tri a+a = a*a := by
  induction a with
  | zero => simp [tri,wt]
  | succ a ih => rw [tri_succ]; nlinarith

theorem rank_rec (n a : ℕ) :
    (∑ s ∈ (range (n+1)).powersetCard (a+1), (X : Poly)^wt s) =
      (∑ s ∈ (range n).powersetCard (a+1), (X : Poly)^wt s) +
      X^n * ∑ s ∈ (range n).powersetCard a, (X : Poly)^wt s := by
  have ne : ∀ s ∈ (range n).powersetCard a, n ∉ s := fun _ h hn =>
    notMem_range_self ((mem_powersetCard.mp h).1 hn)
  have dj : Disjoint ((range n).powersetCard (a+1))
      (((range n).powersetCard a).image (insert n)) := by
    rw [disjoint_left]
    intro s hs hs'
    obtain ⟨t,_,rfl⟩ := mem_image.mp hs'
    exact notMem_range_self ((mem_powersetCard.mp hs).1 (mem_insert_self _ _))
  have inj : Set.InjOn (insert n) (↑((range n).powersetCard a) : Set State) := by
    intro s hs t ht e
    have h := congrArg (fun u : State => u.erase n) e
    simpa only [erase_insert (ne s hs),erase_insert (ne t ht)] using h
  rw [range_add_one, powersetCard_succ_insert notMem_range_self, sum_union dj,
      sum_image inj, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [wt,sum_insert (ne _ hs),pow_add]
  rfl

theorem G_ranks (a b : ℕ) :
    X^(tri a) * G a b = ∑ s ∈ (range (a+b)).powersetCard a, (X : Poly)^wt s := by
  induction a generalizing b with
  | zero => simp [tri,wt]
  | succ a ia =>
    induction b with
    | zero =>
      have eq : (range (a+1)).powersetCard (a+1) = {range (a+1)} := by
        simpa only [card_range] using powersetCard_self (range (a+1))
      simp [eq,tri]
    | succ b ib =>
      rw [← Nat.add_assoc (a+1) b 1,rank_rec, G, mul_add,ib, ← mul_assoc, ← pow_add,
        show tri (a+1)+(b+1)=a+1+b+tri a by rw [tri_succ]; omega, pow_add, mul_assoc,
        ia,show a+(b+1)=a+1+b by omega]

theorem G_count (a b t : ℕ) : (G a b).coeff t = (grade (a+b) a (t+tri a)).card := by
  rw [← coeff_X_pow_mul (G a b) (tri a) t,G_ranks,finsetSum_coeff,grade,Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [coeff_X_pow,eq_comm (a:=t+tri a)]

end Narayana
