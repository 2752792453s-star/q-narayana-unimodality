module

public import Narayana.Variance
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

noncomputable section
namespace Narayana.Arc
open Finset Real MeasureTheory
open scoped Topology

/-!
The positive functional behind the local logarithm is a convergent
sum of ordinary interval integrals. We keep total mass v/2, without
normalizing to a probability measure.
-/

abbrev window := Set.Icc (0:ℝ) 0.23

structure Band (x y : ℝ) : Prop where
  pos : 0 < x
  le : x ≤ y
  small : x ≤ 1
  large : y ≤ 3

def loc (x : ℝ) (h : ℕ) : ℝ := (x/(2*π*(h+1)))^2

def piece (x y : ℝ) (f : ℝ → ℝ) (h : ℕ) :=
  ∫ z in loc x h..loc y h, f z

def accum (x y : ℝ) (f : ℝ → ℝ) := ∑' h, piece x y f h

theorem loc_two (x : ℝ) : HasSum (loc x) (x^2/24) := by
  have h := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
  simp only [sum_range_one,Nat.cast_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,div_zero,sub_zero] at h
  have hh := h.mul_left (x^2/(4*π^2))
  have eq : x^2/(4*π^2)*(π^2/6) = x^2/24 := by have := Real.pi_pos; field_simp; ring
  rw [eq] at hh
  apply hh.congr_fun
  intro j
  unfold loc
  push_cast
  have := Real.pi_pos
  field_simp; ring

theorem loc_four (x : ℝ) : HasSum (fun j => loc x j ^ 2) (x^4/1440) := by
  have h := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_four
  simp only [sum_range_one,Nat.cast_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,div_zero,sub_zero] at h
  have hh := h.mul_left (x^4/(16*π^4))
  have eq : x^4/(16*π^4)*(π^4/90) = x^4/1440 := by have := Real.pi_pos; field_simp; ring
  rw [eq] at hh
  apply hh.congr_fun
  intro j
  unfold loc
  push_cast
  have := Real.pi_pos
  field_simp; ring

theorem accum_const (x y c : ℝ) : accum x y (fun _ => c) = (y^2-x^2)/24*c := by
  have h := ((loc_two y).sub (loc_two x)).mul_right c
  rw [show y^2/24-x^2/24=(y^2-x^2)/24 by ring] at h
  exact (h.congr_fun (g:=piece x y (fun _ => c)) fun j => by
    rw [piece,intervalIntegral.integral_const,smul_eq_mul]).tsum_eq

theorem accum_id (x y : ℝ) : accum x y (fun z => z) = (y^4-x^4)/2880 := by
  have h := ((loc_four y).sub (loc_four x)).mul_right (1/2)
  rw [show (y^4/1440-x^4/1440)*(1/2)=(y^4-x^4)/2880 by ring] at h
  exact (h.congr_fun (g:=piece x y (fun z => z)) fun j => by
    rw [piece,integral_id]; ring).tsum_eq

variable {x y : ℝ} {f g : ℝ → ℝ} (h : Band x y)
include h

theorem Band.ypos : 0 < y := h.pos.trans_le h.le

theorem Band.ordered (j : ℕ) : loc x j ≤ loc y j := by
  unfold loc
  have := h.pos
  gcongr
  exact h.le

theorem Band.inside (j : ℕ) : Set.Icc (loc x j) (loc y j) ⊆ window := by
  refine Set.Icc_subset_Icc (sq_nonneg _) ?_
  have hp : 3.14 < π := Real.pi_gt_d2
  have h₁ : y/(2*π*(j+1)) ≤ 3/6.28 := by
    have hj : 0 ≤ (j:ℝ) := by positivity
    gcongr
    · exact h.large
    · nlinarith
  have hy := h.ypos
  exact le_trans (pow_le_pow_left₀ (by positivity) h₁ 2) (by norm_num)

theorem Band.integrable (hf : ContinuousOn f window) (j : ℕ) :
    IntervalIntegrable f volume (loc x j) (loc y j) := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le (h.ordered j)]
  exact hf.mono (h.inside j)

theorem Band.summable (hf : ContinuousOn f window) : Summable (piece x y f) := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  apply Summable.of_norm_bounded (((loc_two y).sub (loc_two x)).mul_left C).summable
  intro j
  rw [← abs_of_nonneg (sub_nonneg.mpr (h.ordered j))]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  rw [Set.uIoc_of_le (h.ordered j)]
  exact fun z hz => hC _ (h.inside j ⟨hz.1.le,hz.2⟩)

theorem Band.mono (hf : ContinuousOn f window) (hg : ContinuousOn g window)
    (hle : ∀ z ∈ window, f z ≤ g z) : accum x y f ≤ accum x y g :=
  (h.summable hf).tsum_le_tsum (fun j => intervalIntegral.integral_mono_on
    (h.ordered j) (h.integrable hf j) (h.integrable hg j) (fun z hz => hle z (h.inside j hz)))
    (h.summable hg)

theorem Band.add (hf : ContinuousOn f window) (hg : ContinuousOn g window) :
    accum x y (fun z => f z + g z) = accum x y f + accum x y g := by
  unfold accum
  rw [← (h.summable hf).tsum_add (h.summable hg)]
  exact tsum_congr fun j => intervalIntegral.integral_add (h.integrable hf j) (h.integrable hg j)

theorem Band.sub (hf : ContinuousOn f window) (hg : ContinuousOn g window) :
    accum x y (fun z => f z - g z) = accum x y f - accum x y g := by
  unfold accum
  rw [← (h.summable hf).tsum_sub (h.summable hg)]
  exact tsum_congr fun j => intervalIntegral.integral_sub (h.integrable hf j) (h.integrable hg j)

omit h in
theorem accum_scale (x y c : ℝ) (f : ℝ → ℝ) :
    accum x y (fun z => c*f z) = c*accum x y f := by
  simp only [accum,piece,intervalIntegral.integral_const_mul,tsum_mul_left]

theorem Band.moment : accum x y (fun z => z) ≤ (y^2-x^2)/288 := by
  rw [accum_id]
  have xx : x^2 ≤ 1^2 := pow_le_pow_left₀ h.pos.le h.small _
  have yy : y^2 ≤ 3^2 := pow_le_pow_left₀ h.ypos.le h.large _
  have hl := pow_le_pow_left₀ h.pos.le h.le 2
  nlinarith [mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ 10-x^2-y^2 by linarith)]

end Narayana.Arc
