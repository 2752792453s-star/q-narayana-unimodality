module

public import Narayana.ArrayProof
public import Narayana.Existence

@[expose] public section

/-! Relate the executable arrays to coefficients in ℤ[X]. -/
namespace Narayana
open Polynomial Finset
namespace Check

theorem cut_delta (x : ℕ) (p : Poly) : cut x (delta p) = delta (d x * p) := by
  funext i
  unfold cut lag
  rw [d,sub_mul,one_mul,show delta (p-X^x*p) i = delta p i - delta (X^x*p) i by
    simp [delta,mul_sub],delta_shift]

theorem step_delta (m a b : ℕ) :
    cut (b+1) (cut (m+b+1) (delta (P m a (b+1)))) =
      cut (a+b+1) (cut (m+a+b+1) (delta (P m a b))) := by
  rw [cut_delta, cut_delta, cut_delta, cut_delta, ← mul_assoc, ← mul_assoc,
      Nat.add_assoc m b 1, Nat.add_assoc a b 1, Nat.add_assoc (m+a) b 1]
  exact congrArg delta (P_rec m a b)

theorem base_zero (n : ℕ) : EqTo n (read #[1,-1]) (delta 1) := by
  rintro (_|(_|i)) _
  · simp [read]
  · simp [read,delta_succ,coeff_one]
  · rw [delta_succ]
    simp [read,coeff_one]

theorem base_ok (m t : ℕ) :
    EqTo (m*m/2+1) (read (base m t)) (delta (G m t)) := by
  induction t with
  | zero => rw [G_right,base]; exact base_zero _
  | succ t ih =>
    rw [base]
    apply EqTo.cancel (Nat.succ_pos t)
    have eq := (pass_correct (read (base m t)) (m*m/2+1) (m+t+1) (Nat.succ_pos t)).trans
      (ih.cut_eq (m+t+1))
    rw [cut_delta,G_step]
    rwa [cut_delta] at eq

theorem delta_reflect {p : Poly} {D : ℕ} (h : Shape p D) (i j : ℕ) (he : i+j=D+1) :
    delta p i = -delta p j := by
  cases i with
  | zero =>
    rw [show j=D+1 by omega,delta_zero,delta_succ,h.bound (D+1) (by omega),
        h.mirror 0 D (by omega)]
    omega
  | succ i =>
    cases j with
    | zero =>
      rw [delta_succ,delta_zero,h.bound _ (by omega),h.mirror i 0 (by omega)]
      omega
    | succ j =>
      rw [delta_succ,delta_succ,h.mirror (i+1) j (by omega),h.mirror i (j+1) (by omega)]
      omega

def Stores (p : Poly) (D : ℕ) (s : Buffer) : Prop :=
  s.size = D/2+1 ∧ EqTo (D/2+1) (read s) (delta p)

theorem base_stores {m : ℕ} (hm : 0 < m) :
    Stores (P m 0 0) (D m 0 0) (base m m) := by
  rw [P_edge, show D m 0 0=m*m by simp [D]]
  refine ⟨?_,base_ok m m⟩
  cases m with
  | zero => omega
  | succ m => rw [base,pass_size]

theorem Stores.restore {p : Poly} {D : ℕ} {s : Buffer}
    (hs : Stores p D s) (h : Shape p D) : reflected s D = delta p := by
  funext i
  obtain ⟨size,e⟩ := hs
  unfold reflected
  split
  · rename_i hi
    have t := e i (by omega)
    rwa [read,dite_eq_left hi] at t
  split
  · rename_i hi
    have t := delta_reflect h i (D+1-i) (by omega)
    by_cases hv : D+1-i < D/2+1
    · rw [t,e _ hv]
    have hf : D+1-i=i := by omega
    rw [hf] at t ⊢
    rw [read,dite_eq_right (by omega)]
    omega
  · cases i with
    | zero => omega
    | succ i =>
      rw [delta_succ,h.bound _ (by omega),h.bound _ (by omega)]
      omega

theorem advance_ok {m a b : ℕ} {old : Buffer}
    (h : Stores (P m a b) (D m a b) old) :
    Stores (P m a (b+1)) (D m a (b+1)) (advance m a b old) := by
  have e : D m a (b+1)/2 = D m a b/2+a := by unfold D; rw [Nat.mul_add,mul_one]; omega
  unfold advance
  change Stores _ _ (pass (D m a b/2+a+1) _ _ (read (pass _ _ _ (reflected _ (D m a b)))))
  rw [h.restore (P_shape _ _ _)]
  unfold Stores
  rw [e,pass_size]
  refine ⟨rfl, EqTo.cancel (Nat.succ_pos (m+b)) (EqTo.cancel (Nat.succ_pos b) ?_)⟩
  rw [step_delta]
  exact double_pass _ _ _ _ (by omega) (by omega)

end Check
end Narayana
