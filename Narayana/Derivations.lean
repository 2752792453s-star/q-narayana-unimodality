module

public import Narayana.Monomials
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Tactic.Module

@[expose] public section

/-!
The two derivations on the symmetric algebra of binary forms.
All uses of the `sl₂` relations below are proved explicitly on generators.
-/
noncomputable section
namespace Narayana.Prim
open Finsupp

def E (b : ℕ) : Derivation ℚ R R :=
  MvPolynomial.mkDerivation ℚ (fun i => ((b:ℚ)-i) • x (i+1))
def F : Derivation ℚ R R := MvPolynomial.mkDerivation ℚ (fun i => (i:ℚ) • x (i-1))

theorem E_x (b i : ℕ) : E b (x i) = ((b:ℚ)-i) • x (i+1) :=
  MvPolynomial.mkDerivation_X ℚ _ _
theorem F_x (i : ℕ) : F (x i) = (i:ℚ) • x (i-1) :=
  MvPolynomial.mkDerivation_X ℚ _ _

def ht (a b k : ℕ) : ℚ := (a:ℚ)*b-2*k

structure Acts (a b k : ℕ) (f : R) : Prop where
  mem : f ∈ V a b k
  up : E b f ∈ V a b (k+1)
  down : F f ∈ V a b (k-1)
  base : k = 0 → F f = 0
  rel : F (E b f) - E b (F f) = ht a b k • f

variable {a b c k l i : ℕ} {f g : R}

theorem acts_unit (hi : i ≤ b) : Acts 1 b i (x i) := by
  refine ⟨unit_mem hi,?_,?_,?_,?_⟩
  · rw [E_x]
    rcases hi.eq_or_lt with rfl|h
    · simp
    · exact Submodule.smul_mem _ _ (unit_mem h)
  · rw [F_x]
    exact Submodule.smul_mem _ _ (unit_mem (by omega))
  · rintro rfl
    simp [F_x]
  · unfold ht
    cases i with
    | zero => simp [E_x,F_x,Derivation.map_smul]
    | succ i =>
      simp only [E_x,F_x,Derivation.map_smul,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
      module

theorem acts_const (b : ℕ) : Acts 0 b 0 1 := by
  refine ⟨one_mem _,?_,?_,?_,?_⟩ <;> simp [ht,Derivation.map_one_eq_zero,Derivation.map_zero]

theorem Acts.mul (hf : Acts a b k f) (hg : Acts c b l g) : Acts (a+c) b (k+l) (f*g) := by
  refine ⟨V_mul hf.mem hg.mem,?_,?_,?_,?_⟩
  · rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,mul_comm g]
    refine Submodule.add_mem _ ?_ ?_
    · rw [show k+l+1=k+(l+1) by omega]
      exact V_mul hf.mem hg.up
    · rw [show k+l+1=k+1+l by omega]
      exact V_mul hf.up hg.mem
  · rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,mul_comm g]
    refine Submodule.add_mem _ ?_ ?_
    · by_cases h : l=0
      · simp [hg.base h]
      rw [show k+l-1=k+(l-1) by omega]
      exact V_mul hf.mem hg.down
    · by_cases h : k=0
      · simp [hf.base h]
      rw [show k+l-1=k-1+l by omega]
      exact V_mul hf.down hg.mem
  · intro h
    simp [Derivation.leibniz,hf.base (by omega),hg.base (by omega)]
  · calc
      _ = f*(F (E b g)-E b (F g)) + (F (E b f)-E b (F f))*g := by
        simp only [Derivation.leibniz,smul_eq_mul,Derivation.map_add]
        ring
      _ = _ := by
        rw [hf.rel,hg.rel,mul_smul_comm,smul_mul_assoc,← add_smul]
        congr 1
        unfold ht
        push_cast
        ring

theorem acts_mono {e : Exp} (h : e ∈ box a b k) : Acts a b k (mono e) := by
  induction a generalizing e k with
  | zero =>
    obtain ⟨deg,_,rfl⟩ := mem_box.mp h
    rw [(degree_eq_zero_iff _).mp deg,mono_zero,map_zero]
    exact acts_const _
  | succ a ih =>
    obtain ⟨deg,bd,rfl⟩ := mem_box.mp h
    have en : e ≠ 0 := by intro he; simp [he] at deg
    obtain ⟨i,hi⟩ := Finsupp.ne_iff.mp en
    have ib : i ≤ b := le_of_not_gt fun ht => hi (bd i ht)
    let d := e - unitE i
    have hd : d + unitE i = e := sub_add_single_one_cancel hi
    have deg' : d.degree = a := by
      rw [← hd,map_add,deg_unit] at deg
      omega
    have bd' : Bdd b d := by
      intro j hj
      have t : (d+unitE i) j = 0 := by rw [hd,bd j hj]
      rw [add_apply,(bdd_unit ib) j hj,add_zero] at t
      exact t
    have h1 := ih (mem_box.mpr ⟨deg',bd',rfl⟩)
    rw [← hd,map_add,mass_unit,mono_add]
    exact h1.mul (acts_unit ib)

theorem acts (hf : f ∈ V a b k) : Acts a b k f := by
  refine Submodule.span_induction (p:=fun f _ => Acts a b k f) ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨⟨e,he⟩,rfl⟩
    exact acts_mono he
  · constructor <;> simp [Derivation.map_zero]
  · intro u v _ _ hu hv
    refine ⟨Submodule.add_mem _ hu.mem hv.mem,?_,?_,?_,?_⟩
    · rw [Derivation.map_add]; exact Submodule.add_mem _ hu.up hv.up
    · rw [Derivation.map_add]; exact Submodule.add_mem _ hu.down hv.down
    · intro h; rw [Derivation.map_add,hu.base h,hv.base h,zero_add]
    · simp only [Derivation.map_add,smul_add,← hu.rel,← hv.rel]
      abel
  · intro r u _ hu
    refine ⟨Submodule.smul_mem _ _ hu.mem,?_,?_,?_,?_⟩
    · rw [Derivation.map_smul]; exact Submodule.smul_mem _ _ hu.up
    · rw [Derivation.map_smul]; exact Submodule.smul_mem _ _ hu.down
    · intro h; rw [Derivation.map_smul,hu.base h,smul_zero]
    · simp only [Derivation.map_smul,← smul_sub,hu.rel]
      exact smul_comm _ _ _

end Narayana.Prim
