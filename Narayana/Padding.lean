module

public import Narayana.LowProof

@[expose] public section

noncomputable section
namespace Narayana.Start
open Finset Polynomial Check

/-!
For the first coefficients a single polynomial suffices for every
m ≥ 108. After multiplication by G(a,b), cancel the common denominator
and recover only inverse factors with positive exponents.
-/
variable {m a b n i j s t L : ℕ} {p q : Poly}

/-- Factors at degrees s+1 through t, including the empty case. -/
def between (s t : ℕ) := group s (t-s)

theorem between_icc (s t : ℕ) :
    between s t = ∏ j ∈ Icc (s+1) t, d j := by
  have h : Ico (s+1) (t+1) = Icc (s+1) t := by ext; simp
  rw [← h,prod_Ico_eq_prod_range,Nat.succ_sub_succ_eq_sub]
  unfold between group
  exact prod_congr rfl fun j _ => by rw [show s+(j+1)=s+1+j by omega]

theorem between_fac (h : s ≤ t) : fac s * between s t = fac t := by
  rw [between,group_fac,Nat.add_sub_of_le h]

theorem cancel_group {s t : ℕ}
    (h : EqTo n (group s t * p).coeff (group s t * q).coeff) : EqTo n p.coeff q.coeff := by
  induction t with
  | zero => simpa [group] using h
  | succ t ih =>
    apply ih
    apply EqTo.cancel (show 0 < s+(t+1) by omega)
    rw [cut_coeff,cut_coeff,← mul_assoc,← mul_assoc,mul_comm (d _)]
    unfold group at *
    rwa [prod_range_succ] at h

theorem undo_factor (hj : 0 < j) (h : Pos n (d j * p)) : Pos n p := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk
    have he := h k hk
    rw [← cut_coeff,cut,lag] at he
    split at he
    · linarith [ih (k-j) (by omega) (by omega)]
    simpa using he

theorem undo_group (s t : ℕ) (h : Pos n (group s t * p)) : Pos n p := by
  induction t with
  | zero => simpa [group] using h
  | succ t ih =>
    apply ih
    apply undo_factor (show 0 < s+(t+1) by omega)
    rw [← mul_assoc,mul_comm (d _)]
    unfold group at *
    rwa [prod_range_succ] at h

theorem undo_between (s t : ℕ) (h : Pos n (between s t * p)) : Pos n p :=
  undo_group s _ h

theorem past_end (hs : n ≤ s+1) (t : ℕ) (p : Poly) :
    EqTo n (between s t * p).coeff p.coeff := by
  unfold between
  generalize t-s = l
  induction l with
  | zero => intro k _; simp [group]
  | succ l ih =>
    intro k hk
    rw [group,prod_range_succ,mul_comm _ (d _),mul_assoc,← cut_coeff,cut,lag,
      ite_eq_right (by omega),sub_zero]
    exact ih k hk

def spare (s i j L : ℕ) := between s i * between (i+j) L

theorem spare_eq (hs : s ≤ i) (hL : i+j ≤ L) :
    spare s i j L * group i j = between s L := by
  apply mul_left_cancel₀ (fac_ne s)
  rw [between_fac (by omega : s ≤ L),spare]
  calc
    _ = (fac s * between s i * group i j) * between (i+j) L := by ring
    _ = fac L := by rw [between_fac hs,group_fac,between_fac hL]

theorem undo_spare (s i j L : ℕ) (h : Pos n (spare s i j L * p)) : Pos n p := by
  rw [spare,mul_assoc] at h
  exact undo_between _ _ (undo_between _ _ h)

end Narayana.Start
