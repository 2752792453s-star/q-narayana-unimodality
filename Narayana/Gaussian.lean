module

public import Narayana.Weights

@[expose] public section

/-! Proof of weak unimodality of Gaussian polynomials over all rectangles. -/
noncomputable section
namespace Narayana
open Finset
namespace Ladder
variable {n a t : ℕ} {f : Vec}

theorem descend (hf : On n a t f) {μ : ℚ} (e : L n (R n f) = (-μ) • f) :
    R n (L n f) = (-(μ+level n a t)) • f := by
  have hc := hf.bracket
  rw [e] at hc
  funext s
  have eq := congrFun hc s
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at eq ⊢
  linarith

/-- In positive weight, LR has no nonpositive eigenvalue.
Descending once replaces μ by μ + level. -/
theorem no_nonpositive (hf : On n a t f) (ht : 0 < level n a t)
    (μ : ℚ) (hμ : 0 ≤ μ) (e : L n (R n f) = (-μ) • f) : f = 0 := by
  induction t generalizing f μ with
  | zero =>
    have key := descend hf e
    have hl : L n f = 0 := by
      funext s
      by_contra hn
      have eq : wt s + 1 = 0 := (hf.lower_info hn).2.2
      omega
    rw [hl,map_zero] at key
    exact (smul_eq_zero.mp key.symm).resolve_left
      (neg_ne_zero.mpr (add_pos_of_nonneg_of_pos hμ ht).ne')
  | succ t ih =>
    have key := descend hf e
    have pos := add_pos_of_nonneg_of_pos hμ ht
    have ht' : 0 < level n a t := by
      unfold level at ht ⊢
      push_cast at ht
      linarith
    have hl := ih hf.lower ht' _ pos.le (by rw [key,map_smul])
    rw [hl,map_zero] at key
    exact (smul_eq_zero.mp key.symm).resolve_left (neg_ne_zero.mpr pos.ne')

theorem raise_injective (hf : On n a t f) (ht : 0 < level n a t) (e : R n f = 0) :
    f = 0 :=
  no_nonpositive hf ht 0 le_rfl (by rw [e,map_zero,neg_zero,zero_smul])

/-- Extend by zero before applying the raising operator. -/
def extend (S : Finset State) : (↥S → ℚ) →ₗ[ℚ] Vec where
  toFun v s := if h : s ∈ S then v ⟨s,h⟩ else 0
  map_add' v u := by ext s; simp only [Pi.add_apply]; split <;> simp
  map_smul' c v := by ext s; simp only [RingHom.id_apply,Pi.smul_apply]; split <;> simp

theorem extend_apply (S : Finset State) (v : ↥S → ℚ) (u : ↥S) : extend S v u = v u := by
  simp [extend,u.property]

theorem extend_on (v : ↥(grade n a t) → ℚ) : On n a t (extend _ v) := by
  intro s h
  by_contra e
  simp [extend,e] at h

def restriction (S : Finset State) : Vec →ₗ[ℚ] (↥S → ℚ) where
  toFun f s := f s
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem card_step (ht : 0 < level n a t) : (grade n a t).card ≤ (grade n a (t+1)).card := by
  let A := grade n a t
  let B := grade n a (t+1)
  let H := (restriction B).comp ((R n).comp (extend A))
  have inj : Function.Injective H := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have e : R n (extend A v) = 0 := by
      funext s
      by_contra hs
      have hs' : s ∈ B := (extend_on v).raise s hs
      exact hs (congrFun hv ⟨s,hs'⟩)
    have ev := raise_injective (extend_on v) ht e
    funext s
    exact (extend_apply A v s).symm.trans (congrFun ev s)
  have hc := LinearMap.finrank_le_finrank_of_injective inj
  rw [Module.finrank_fintype_fun_eq_card,Module.finrank_fintype_fun_eq_card,
      Fintype.card_coe,Fintype.card_coe] at hc
  exact hc

end Ladder

theorem G_hill (a b : ℕ) : Hill (G a b) (a*b) := by
  refine ⟨G_shape a b, ?_⟩
  rintro (_|k) hk
  · simp [G_const]
  rw [delta_succ,sub_nonneg,G_count,G_count,show k+1+tri a=k+tri a+1 by omega]
  have pos : 0 < Ladder.level (a+b) a (k+tri a) := by
    have ht : (2:ℚ)*(tri a)+a = (a:ℚ)*a := by exact_mod_cast tri_double a
    have hk' : (2:ℚ)*(k+1) ≤ (a:ℚ)*b := by exact_mod_cast hk
    unfold Ladder.level
    push_cast
    linarith
  exact_mod_cast Ladder.card_step pos

end Narayana
