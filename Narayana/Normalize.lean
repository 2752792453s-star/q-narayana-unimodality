module

public import Narayana.Extraction

@[expose] public section

noncomputable section
namespace Narayana.Arc
open Finset Real MeasureTheory
open scoped Topology

/-! The common radius for the two adjacent coefficients. The factor
P(1) cancels in H(w)/H(u), so our center is unnormalised. -/

def center (N : ℝ) (L : ℕ) (p : Poly) (w : ℂ) :=
  Complex.exp ((L:ℂ)*w/(2*N)) * ev (qAt N w) p

def offset (N : ℝ) (L k : ℕ) := ((L:ℝ)+1-2*k)/(2*N)

def pref (N : ℝ) (w : ℂ) := 2 * (N:ℂ) * Complex.sinh (w/(2*N))

def kernel (N u d : ℝ) (H : ℂ → ℂ) (w : ℂ) :=
  pref N w * (H w / H u) * Complex.exp (-(d:ℂ)*(w-u))

theorem pref_eq (N : ℝ) (w : ℂ) :
    pref N w = N * Complex.exp (w/(2*N)) * (1-qAt N w) := by
  have he : -(w/(2*N)) = w/(2*(N:ℂ)) + (-w/N) := by ring
  rw [pref,Complex.sinh,he,Complex.exp_add,qAt]
  ring

theorem kernel_wave {N u h : ℝ} {L : ℕ} {p : Poly}
    (hh : center N L p u = (h:ℂ)) (k : ℕ) :
    kernel N u (offset N L k) (center N L p) =
      fun w => ((N * Real.exp (offset N L k*u)/h : ℝ) : ℂ) * wave N k ((1-Polynomial.X)*p) w := by
  funext w
  rw [kernel,hh,pref_eq,center,wave,map_mul,map_sub,map_one,ev_X]
  push_cast
  have he : Complex.exp (w/(2*N)) * Complex.exp ((L:ℂ)*w/(2*N)) *
      Complex.exp (-(offset N L k:ℂ)*(w-u)) =
      Complex.exp ((offset N L k:ℂ)*u) * Complex.exp ((k:ℂ)*w/N) := by
    rw [← Complex.exp_add,← Complex.exp_add,← Complex.exp_add,offset]
    push_cast
    congr 1
    ring
  calc
    _ = N / (h:ℂ) * ((1-qAt N w)*ev (qAt N w) p) *
        (Complex.exp (w/(2*N))*Complex.exp ((L:ℂ)*w/(2*N))*
          Complex.exp (-(offset N L k:ℂ)*(w-u))) := by ring
    _ = _ := by rw [he]; ring

theorem kernel_extract {N u h : ℝ} {k L : ℕ} {p : Poly}
    (hN : 0 < N) (hh : center N L p u = (h:ℂ)) (hp : 0 < h)
    (hi : 0 < contour (kernel N u (offset N L k) (center N L p)) N u) :
    0 < delta p k :=
  extract_positive hN (div_pos (mul_pos hN (Real.exp_pos _)) hp) (kernel_wave hh k) hi

theorem kernel_cont {N u d : ℝ} {L : ℕ} {p : Poly} :
    Continuous (kernel N u d (center N L p)) := by
  have he : Continuous (fun w => ev (qAt N w) p) := by
    simp_rw [ev_sum _ p (Nat.lt_succ_self p.natDegree)]
    unfold qAt
    fun_prop
  unfold kernel pref center
  fun_prop

def value (x : ℝ) (p : Poly) := ∑ i ∈ range (p.natDegree+1), (p.coeff i : ℝ)*x^i

theorem ev_real (x : ℝ) (p : Poly) : ev x p = (value x p : ℂ) := by
  rw [ev_sum _ p (Nat.lt_succ_self _),value]
  push_cast
  rfl

theorem value_pos {L : ℕ} {p : Poly} (hp : Shape p L) (h0 : 0 < p.coeff 0)
    {x : ℝ} (hx : 0 ≤ x) : 0 < value x p := by
  have nn : ∀ i, (0:ℝ) ≤ p.coeff i := fun i => by exact_mod_cast hp.nn i
  refine Finset.sum_pos' (fun i _ => mul_nonneg (nn _) (pow_nonneg hx _))
    ⟨0,mem_range.mpr (Nat.succ_pos _),?_⟩
  rw [pow_zero,mul_one]
  exact_mod_cast h0

theorem norm_ev_le {L : ℕ} {p : Poly} (hp : Shape p L) (z : ℂ) :
    ‖ev z p‖ ≤ value ‖z‖ p := by
  rw [ev_sum _ p (Nat.lt_succ_self _),value]
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum ?_)
  intro i _
  rw [norm_mul,norm_pow,← Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (show (0:ℝ) ≤ p.coeff i by exact_mod_cast hp.nn i)]

def axis (N : ℝ) (L : ℕ) (p : Poly) (s : ℝ) :=
  Real.exp ((L:ℝ)*s/(2*N)) * value (Real.exp (-s/N)) p

theorem center_axis (N : ℝ) (L : ℕ) (p : Poly) (s : ℝ) :
    center N L p s = (axis N L p s : ℂ) := by
  rw [axis,Complex.ofReal_mul,← ev_real,center,qAt]
  push_cast
  rfl

theorem axis_pos {N s : ℝ} {L : ℕ} {p : Poly} (hp : Shape p L) (h0 : 0 < p.coeff 0) :
    0 < axis N L p s :=
  mul_pos (Real.exp_pos _) (value_pos hp h0 (Real.exp_pos _).le)

theorem center_le {L : ℕ} {p : Poly} (hp : Shape p L) (N s t : ℝ) :
    ‖center N L p (pt s t)‖ ≤ axis N L p s := by
  rw [center,norm_mul,Complex.norm_exp,axis]
  have h : ((L:ℂ)*pt s t/(2*N)).re = (L:ℝ)*s/(2*N) := by
    rw [← Complex.ofReal_ofNat (n:=2),← Complex.ofReal_mul,Complex.div_ofReal_re,
      ← Complex.ofReal_natCast,Complex.re_ofReal_mul,pt_re]
  have hq : ‖qAt N (pt s t)‖ = Real.exp (-s/N) := by
    rw [qAt,Complex.norm_exp,Complex.div_ofReal_re,Complex.neg_re,pt_re]
  rw [h,← hq]
  exact mul_le_mul_of_nonneg_left (norm_ev_le hp _) (Real.exp_pos _).le

end Narayana.Arc
