module

public import Narayana.Gaussian
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

@[expose] public section

/-!
Rectangular partitions as monomials. This second realization will allow
us to *multiply* nonzero primitive vectors. The coefficient identity is
proved independently from Pascal recursion.
-/
noncomputable section
namespace Narayana.Prim
open Finset Finsupp Polynomial

abbrev Exp := ℕ →₀ ℕ
abbrev R := MvPolynomial ℕ ℚ
def mass : Exp →+ ℕ := Finsupp.weight (fun i : ℕ => i)
def Bdd (b : ℕ) (e : Exp) := ∀ i, b < i → e i = 0
def unitE (i : ℕ) : Exp := Finsupp.single i 1

@[simp] theorem mass_single (i r : ℕ) : mass (Finsupp.single i r) = r*i := by
  change Finsupp.weight (fun i : ℕ => i) (Finsupp.single i r) = _
  rw [weight_single]; rfl

@[simp] theorem mass_unit (i : ℕ) : mass (unitE i) = i := by simp [unitE]
@[simp] theorem deg_unit (i : ℕ) : (unitE i).degree = 1 := by simp [unitE]

theorem bdd_unit {b i : ℕ} (hi : i ≤ b) : Bdd b (unitE i) :=
  fun _ h => single_eq_of_ne (by omega)

theorem Bdd.add {b : ℕ} {e d : Exp} (he : Bdd b e) (hd : Bdd b d) : Bdd b (e+d) :=
  fun i h => by rw [add_apply,he i h,hd i h,add_zero]

def mons : ℕ → ℕ → Finset Exp
  | 0,_ => {0}
  | a+1,0 => {Finsupp.single 0 (a+1)}
  | a+1,b+1 => mons (a+1) b ∪ (mons a (b+1)).image (· + unitE (b+1))

theorem mem_mons {a b : ℕ} {e : Exp} : e ∈ mons a b ↔ e.degree=a ∧ Bdd b e := by
  induction a generalizing b e with
  | zero =>
    rw [mons,mem_singleton,degree_eq_zero_iff]
    exact ⟨fun h => ⟨h,by subst e; simp [Bdd]⟩,And.left⟩
  | succ a ia =>
    induction b generalizing e with
    | zero =>
      rw [mons,mem_singleton]
      constructor
      · rintro rfl
        exact ⟨degree_single _ _,fun _ h => single_eq_of_ne (by omega)⟩
      · rintro ⟨deg,bd⟩
        have h : e = Finsupp.single 0 (e 0) := by
          ext i
          by_cases hi : i=0
          · subst i; rw [single_eq_same]
          · rw [single_eq_of_ne hi, bd i (by omega)]
        have eh := congrArg Finsupp.degree h
        rw [degree_single,deg] at eh
        exact h.trans (by rw [eh])
    | succ b ib =>
      rw [mons,mem_union,ib,mem_image]
      constructor
      · rintro (⟨deg,bd⟩|⟨d,hd,rfl⟩)
        · exact ⟨deg,fun i hi => bd i (by omega)⟩
        · obtain ⟨deg,bd⟩ := ia.mp hd
          exact ⟨by rw [map_add,deg,deg_unit],bd.add (bdd_unit le_rfl)⟩
      · rintro ⟨deg,bd⟩
        by_cases hn : e (b+1)=0
        · left
          refine ⟨deg,fun i hi => ?_⟩
          rcases (show i=b+1 ∨ b+1 < i by omega) with rfl|h
          · exact hn
          · exact bd i h
        · right
          let d := e - unitE (b+1)
          have h : d + unitE (b+1) = e := sub_add_single_one_cancel hn
          refine ⟨d,ia.mpr ⟨?_,?_⟩,h⟩
          · rw [← h,map_add,deg_unit] at deg
            omega
          · intro i hi
            have ht := congrArg (fun u : Exp => u i) h
            change (d+unitE (b+1)) i = e i at ht
            rw [add_apply,bd i hi, bdd_unit le_rfl i hi,add_zero] at ht
            exact ht

theorem mons_rec (a b : ℕ) : 
    (∑ e ∈ mons (a+1) (b+1), (X : Poly)^mass e) =
    (∑ e ∈ mons (a+1) b, (X : Poly)^mass e) +
    X^(b+1) * ∑ e ∈ mons a (b+1), (X : Poly)^mass e := by
  have dj : Disjoint (mons (a+1) b) ((mons a (b+1)).image (· + unitE (b+1))) := by
    rw [disjoint_left]
    intro s hs hs'
    obtain ⟨t,_,rfl⟩ := mem_image.mp hs'
    have h := (mem_mons.mp hs).2 (b+1) (by omega)
    simp [unitE] at h
  rw [mons,sum_union dj,sum_image (add_left_injective _).injOn,Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [map_add,mass_unit,add_comm,pow_add]

theorem mons_poly (a b : ℕ) : G a b = ∑ e ∈ mons a b, (X : Poly)^mass e := by
  induction a generalizing b with
  | zero => simp [mons]
  | succ a ia =>
    induction b with
    | zero => simp [mons]
    | succ b ib => rw [G,mons_rec,ib,ia]

def box (a b k : ℕ) := (mons a b).filter fun e => mass e = k

theorem mem_box {a b k : ℕ} {e : Exp} :
    e ∈ box a b k ↔ e.degree=a ∧ Bdd b e ∧ mass e=k := by
  rw [box,mem_filter,mem_mons,and_assoc]

theorem coeff_box (a b k : ℕ) : (G a b).coeff k = (box a b k).card := by
  rw [mons_poly,finsetSum_coeff,box,Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [coeff_X_pow,eq_comm (a:=k)]

def mono (e : Exp) : R := MvPolynomial.monomial e 1
def V (a b k : ℕ) : Submodule ℚ R :=
  Submodule.span ℚ (Set.range fun e : ↥(box a b k) => mono e)

instance finite_grade (a b k : ℕ) : Module.Finite ℚ (V a b k) :=
  Module.Finite.span_of_finite _ (Set.finite_range _)

theorem rank_eq (a b k : ℕ) : (G a b).coeff k = Module.finrank ℚ (V a b k) := by
  have li : LinearIndependent ℚ (fun e : ↥(box a b k) => mono e) := by
    exact (MvPolynomial.basisMonomials ℕ ℚ).linearIndependent.comp _ Subtype.val_injective
  rw [coeff_box,V,finrank_span_eq_card li,Fintype.card_coe]

theorem mono_mem {a b k : ℕ} {e : Exp} (h : e ∈ box a b k) : mono e ∈ V a b k :=
  Submodule.subset_span (Set.mem_range_self (f:=fun d : ↥(box a b k) => mono d) ⟨e,h⟩)

@[simp] theorem mono_zero : mono 0 = 1 := by simp [mono]
theorem mono_add (e d : Exp) : mono (e+d) = mono e * mono d := by
  rw [mono,mono,mono,MvPolynomial.monomial_mul_monomial,one_mul]

theorem one_mem (b : ℕ) : (1 : R) ∈ V 0 b 0 := by
  rw [← mono_zero]
  apply mono_mem
  simp [mem_box,Bdd]

def x (i : ℕ) : R := MvPolynomial.X i

theorem unit_mem {b i : ℕ} (h : i ≤ b) : x i ∈ V 1 b i :=
  mono_mem (e:=unitE i) (mem_box.mpr ⟨deg_unit i,bdd_unit h,mass_unit _⟩)

theorem V_mul {a b c k l : ℕ} {f g : R} (hf : f ∈ V a b k) (hg : g ∈ V c b l) :
    f*g ∈ V (a+c) b (k+l) := by
  refine Submodule.span_induction₂ (p := fun f g _ _ => f*g ∈ V (a+c) b (k+l))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ hf hg
  · rintro _ _ ⟨⟨e,he⟩,rfl⟩ ⟨⟨d,hd⟩,rfl⟩
    obtain ⟨de,be,we⟩ := mem_box.mp he
    obtain ⟨dd,bd,wd⟩ := mem_box.mp hd
    change mono e * mono d ∈ _
    rw [← mono_add]
    exact mono_mem (mem_box.mpr ⟨by rw [map_add,de,dd],be.add bd,by rw [map_add,we,wd]⟩)
  · simp
  · simp
  · intro u v w _ _ _ hu hv; rw [add_mul]; exact Submodule.add_mem _ hu hv
  · intro u v w _ _ _ hv hw; rw [mul_add]; exact Submodule.add_mem _ hv hw
  · intro r u v _ _ h; rw [smul_mul_assoc]; exact Submodule.smul_mem _ r h
  · intro r u v _ _ h; rw [mul_smul_comm]; exact Submodule.smul_mem _ r h

end Narayana.Prim
