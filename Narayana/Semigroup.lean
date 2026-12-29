module

public import Narayana.Derivations

@[expose] public section

/-!
A semigroup inequality for **positive** first differences. Key point:
primitive vectors multiply without cancellation in an integral domain.
-/
noncomputable section
namespace Narayana.Prim
variable {a b c k l : ℕ} {f : R}

theorem descend (hf : f ∈ V a b k) {μ : ℚ} (e : F (E b f) = (-μ) • f) :
    E b (F f) = (-(μ+ht a b k)) • f := by
  have h := (acts hf).rel
  rw [e] at h
  rw [← sub_sub_cancel ((-μ) • f) (E b (F f)), h]
  module

theorem no_nonpositive (hf : f ∈ V a b k) (hk : 0 < ht a b k)
    (μ : ℚ) (hμ : 0 ≤ μ) (e : F (E b f) = (-μ) • f) : f = 0 := by
  induction k generalizing f μ with
  | zero =>
    have key := descend hf e
    rw [(acts hf).base rfl,Derivation.map_zero] at key
    exact (smul_eq_zero.mp key.symm).resolve_left
      (neg_ne_zero.mpr (add_pos_of_nonneg_of_pos hμ hk).ne')
  | succ k ih =>
    have key := descend hf e
    have pos := add_pos_of_nonneg_of_pos hμ hk
    have hk' : 0 < ht a b k := by
      unfold ht at hk ⊢
      push_cast at hk
      linarith
    have hl := ih (acts hf).down hk' _ pos.le (by rw [key,Derivation.map_smul])
    rw [hl,Derivation.map_zero] at key
    exact (smul_eq_zero.mp key.symm).resolve_left (neg_ne_zero.mpr pos.ne')

def up (a b k : ℕ) : V a b k →ₗ[ℚ] V a b (k+1) :=
  ((E b).toLinearMap.domRestrict _).codRestrict _ fun f => (acts f.property).up

def down (a b k : ℕ) : V a b (k+1) →ₗ[ℚ] V a b k :=
  (F.toLinearMap.domRestrict _).codRestrict _ fun f => (acts f.property).down

theorem fe_zero (hk : 2*(k+1) ≤ a*b) (hf : f ∈ V a b k)
    (he : F (E b f) = 0) : f = 0 := by
  have pos : 0 < ht a b k := by
    have h : (2:ℚ)*(k+1) ≤ (a:ℚ)*b := by exact_mod_cast hk
    unfold ht
    linarith
  exact no_nonpositive hf pos 0 le_rfl (by rw [he,neg_zero,zero_smul])

theorem inj (hk : 2*(k+1) ≤ a*b) : Function.Injective (up a b k) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro v hv
  have he : E b v = 0 := congrArg Subtype.val hv
  exact Subtype.ext (fe_zero hk v.property (by rw [he,Derivation.map_zero]))

def Has (a b k : ℕ) : Prop := ∃ f ∈ V a b k, f ≠ 0 ∧ F f = 0

theorem has_succ (hk : 2*(k+1) ≤ a*b) :
    Has a b (k+1) ↔ 0 < delta (G a b) (k+1) := by
  rw [delta_succ,sub_pos,rank_eq,rank_eq,Int.ofNat_lt]
  constructor
  · rintro ⟨f,hf,hn,hz⟩
    have le := LinearMap.finrank_le_finrank_of_injective (inj hk)
    refine lt_of_le_of_ne le ?_
    intro eq
    have sur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq).mp (inj hk)
    obtain ⟨g,hg⟩ := sur ⟨f,hf⟩
    have he : E b g = f := congrArg Subtype.val hg
    have h0 := fe_zero hk g.property (by rw [he,hz])
    rw [h0,Derivation.map_zero] at he
    exact hn he.symm
  · intro h
    have hn : LinearMap.ker (down a b k) ≠ ⊥ := by
      intro hh
      exact (not_le.mpr h) (LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hh))
    obtain ⟨g,hg,gn⟩ := (Submodule.ne_bot_iff _).mp hn
    have eq : down a b k g = 0 := hg
    exact ⟨g,g.property,fun he => gn (Subtype.ext he),congrArg Subtype.val eq⟩

theorem has_zero (a b : ℕ) : Has a b 0 := by
  induction a with
  | zero => exact ⟨1,one_mem b,one_ne_zero,F.map_one_eq_zero⟩
  | succ a ih =>
    obtain ⟨f,hf,hn,hz⟩ := ih
    have h : f*x 0 ∈ V (a+1) b 0 := V_mul (a:=a) (b:=b) (k:=0) (l:=0) (c:=1) hf (unit_mem (Nat.zero_le b))
    exact ⟨_,h,mul_ne_zero hn (MvPolynomial.X_ne_zero (R:=ℚ) (0:ℕ)),(acts h).base rfl⟩

theorem has_iff (hk : 2*k ≤ a*b) : Has a b k ↔ 0 < delta (G a b) k := by
  cases k with
  | zero => simp [has_zero,G_const]
  | succ k => exact has_succ hk

theorem Has.mul (hf : Has a b k) (hg : Has c b l) : Has (a+c) b (k+l) := by
  obtain ⟨f,hf,fn,fz⟩ := hf
  obtain ⟨g,hg,gn,gz⟩ := hg
  exact ⟨_,V_mul hf hg,mul_ne_zero fn gn,by simp [Derivation.leibniz,fz,gz]⟩

theorem positive_add (hk : 2*k ≤ a*b) (hl : 2*l ≤ c*b)
    (hf : 0 < delta (G a b) k) (hg : 0 < delta (G c b) l) :
    0 < delta (G (a+c) b) (k+l) :=
  (has_iff (by rw [add_mul]; omega)).mp (((has_iff hk).mpr hf).mul ((has_iff hl).mpr hg))

end Narayana.Prim
