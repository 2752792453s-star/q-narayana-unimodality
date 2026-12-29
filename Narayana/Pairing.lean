module

public import Narayana.Hyperbolic
public import Narayana.Existence

@[expose] public section

noncomputable section
namespace Narayana.Arc
open Finset Real MeasureTheory
open scoped Topology

/-! The two groups of factors, without any cancellation at a zero.
The variable w lies in the open right half-plane throughout. -/

def first (m a b j : ℕ) := m+(j+1)+(if j < b then a else 0)

def block₁ (m a b : ℕ) (w : ℂ) :=
  ∏ j ∈ range m, qPair m (j+1) (first m a b j) w

def block₂ (m a b : ℕ) (w : ℂ) :=
  ∏ j ∈ range b, qPair m (j+1) (a+(j+1)) w

variable {m a b : ℕ} {w : ℂ}

theorem first_step (hm : 0 < m) (hw : 0 < w.re) (hb : b < m) :
    block₁ m a (b+1) w = block₁ m a b w * qPair m (m+(b+1)) (a+(m+(b+1))) w := by
  let v := qPair m (m+(b+1)) (a+(m+(b+1))) w
  have eq : (∏ j ∈ range m, if b=j then v else 1) = v := by
    rw [prod_ite_eq (b:=fun _ => v),ite_eq_left (mem_range.mpr hb)]
  unfold block₁
  change _ = _ * v
  rw [← eq, ← prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases e : b=j
  · subst j
    rw [ite_eq_left rfl,first,first,ite_eq_left (by omega),ite_eq_right (by omega),Nat.add_zero,Nat.add_comm _ a]
    exact (pair_chain (show 0 < ((m+(b+1) : ℕ):ℝ)/m by positivity) hw).symm
  · rw [ite_eq_right e,first,first,show (if j < b+1 then a else 0) = (if j < b then a else 0) by split_ifs <;> omega,mul_one]

theorem G_prod (N : ℝ) (hN : 0 < N) (hw : 0 < w.re) (a b : ℕ) :
    center N (a*b) (G a b) w = ∏ j ∈ range b, qPair N (j+1) (a+(j+1)) w := by
  induction b with
  | zero => simp [center]
  | succ b ih =>
    have eg := congrArg (ev (qAt N w)) (G_step a b)
    rw [map_mul,map_mul,Nat.add_assoc] at eg
    have eq : ev (qAt N w) (G a (b+1)) =
        ev (qAt N w) (G a b) * (ev (qAt N w) (d (a+(b+1))) / ev (qAt N w) (d (b+1))) := by
      rw [← mul_div_assoc]
      apply (eq_div_iff (ev_d_ne hN hw (Nat.succ_pos b))).mpr
      rw [mul_comm,eg,mul_comm]
    rw [prod_range_succ,← ih,qPair_eq,center,center,eq,Nat.mul_succ]
    rw [Nat.cast_add,add_mul,add_div,Complex.exp_add]
    ring

theorem P_prod_step (hm : 0 < m) (hw : 0 < w.re) (a b : ℕ) :
    center m (D m a (b+1)) (P m a (b+1)) w =
      center m (D m a b) (P m a b) w *
        qPair m (m+(b+1)) (a+(m+(b+1))) w * qPair m (b+1) (a+(b+1)) w := by
  let z := qAt m w
  have ep := congrArg (ev z) (P_rec m a b)
  unfold lo hi at ep
  simp only [map_mul] at ep
  rw [show m+a+(b+1)=a+(m+(b+1)) by omega] at ep
  have hn₁ := ev_d_ne (N:=m) (by positivity) hw (Nat.succ_pos b)
  have hn₂ := ev_d_ne (N:=m) (by positivity) hw (show 0 < m+(b+1) by omega)
  have eq : ev z (P m a (b+1)) =
      ev z (P m a b) * (ev z (d (a+(m+(b+1)))) / ev z (d (m+(b+1)))) *
        (ev z (d (a+(b+1))) / ev z (d (b+1))) := by
    rw [mul_assoc,div_mul_div_comm,← mul_div_assoc]
    apply (eq_div_iff (mul_ne_zero hn₂ hn₁)).mpr
    rw [mul_comm,mul_comm (ev z (d (m+(b+1)))),ep]
    ring
  rw [center,center,eq,qPair_eq,qPair_eq,
    show D m a (b+1)=D m a b+a+a by unfold D; ring]
  simp only [Nat.cast_add,add_mul,add_div,Complex.exp_add,z]
  ring

theorem P_prod (hm : 0 < m) (hw : 0 < w.re) (hb : b ≤ m) (a : ℕ) :
    center m (D m a b) (P m a b) w = block₁ m a b w * block₂ m a b w := by
  induction b with
  | zero =>
    rw [P_edge,show D m a 0=m*m by simp [D],G_prod m (by positivity) hw]
    simp [block₁,block₂,first]
  | succ b ih =>
    rw [P_prod_step hm hw,ih (by omega),first_step hm hw hb,block₂,block₂,prod_range_succ]
    ring

def keys (m b : ℕ) := (range m).disjSum (range b)
def leftEnd (m : ℕ) : ℕ ⊕ ℕ → ℝ
  | .inl j | .inr j => ((j+1:ℕ):ℝ)/m
def rightEnd (m a b : ℕ) : ℕ ⊕ ℕ → ℝ
  | .inl j => (first m a b j:ℝ)/m
  | .inr j => ((a+(j+1):ℕ):ℝ)/m

theorem P_pairs (hm : 0 < m) (hw : 0 < w.re) (hb : b ≤ m) (a : ℕ) :
    center m (D m a b) (P m a b) w =
      ∏ i ∈ keys m b, pair (leftEnd m i) (rightEnd m a b i) w := by
  rw [P_prod hm hw hb,keys,prod_disjSum]
  rfl

theorem ends (hb : 0 < b) (hba : b ≤ a) (ha : a < m)
    {i : ℕ ⊕ ℕ} (h : i ∈ keys m b) :
    0 < leftEnd m i ∧ leftEnd m i ≤ 1 ∧ leftEnd m i ≤ rightEnd m a b i ∧
    rightEnd m a b i ≤ 3 := by
  have hm : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  rcases mem_disjSum.mp h with ⟨j,hj,rfl⟩|⟨j,hj,rfl⟩ <;>
    rw [mem_range] at hj <;>
    simp only [leftEnd,rightEnd,div_pos_iff_of_pos_right hm,div_le_iff₀ hm,one_mul,
      div_mul_cancel₀ _ hm.ne',first] <;>
    norm_cast <;> (try split) <;> omega

end Narayana.Arc
