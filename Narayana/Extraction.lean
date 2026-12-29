module

public import Narayana.Contour

@[expose] public section

noncomputable section
namespace Narayana.Arc
open Finset Real MeasureTheory
open scoped Topology

/-! Fourier inversion for integer polynomials, evaluated on the deformed path. -/
open Polynomial

def ev (z : ℂ) : Poly →+* ℂ := eval₂RingHom (Int.castRingHom ℂ) z

theorem ev_sum (z : ℂ) (p : Poly) {n : ℕ} (hn : p.natDegree < n) :
    ev z p = ∑ i ∈ range n, (p.coeff i : ℂ) * z^i := eval₂_eq_sum_range' _ hn z

@[simp] theorem ev_X (z : ℂ) : ev z X = z := eval₂_X _ _

def qAt (N : ℝ) (w : ℂ) := Complex.exp (-w/N)
def wave (N : ℝ) (k : ℕ) (p : Poly) (w : ℂ) :=
  Complex.exp ((k:ℂ)*w/N) * ev (qAt N w) p

def rate (N : ℝ) (k i : ℕ) := ((k:ℝ)-i)/N
def tone (N : ℝ) (k i : ℕ) (w : ℂ) := Complex.exp ((rate N k i : ℂ)*w)
def ant (N : ℝ) (k i : ℕ) (w : ℂ) :=
  if i=k then w else tone N k i w / (rate N k i : ℂ)

theorem wave_sum (N : ℝ) (k : ℕ) (p : Poly) {n : ℕ} (hn : p.natDegree < n) (w : ℂ) :
    wave N k p w = ∑ i ∈ range n, (p.coeff i : ℂ) * tone N k i w := by
  rw [wave,ev_sum _ _ hn,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [qAt,mul_left_comm,← Complex.exp_natCast_mul,← Complex.exp_add,tone,rate]
  push_cast
  congr 2
  ring

theorem wave_cont (N : ℝ) (k : ℕ) (p : Poly) : Continuous (wave N k p) := by
  simp_rw [funext (wave_sum N k p (Nat.lt_succ_self _))]
  unfold tone
  fun_prop

theorem rate_ne {N : ℝ} (hN : 0 < N) {k i : ℕ} (h : i ≠ k) :
    rate N k i ≠ 0 :=
  div_ne_zero (sub_ne_zero.mpr (by exact_mod_cast h.symm)) hN.ne'

theorem ant_deriv {N : ℝ} (hN : 0 < N) (k i : ℕ) (w : ℂ) :
    HasDerivAt (ant N k i) (tone N k i w) w := by
  by_cases h : i=k
  · subst i
    simpa [funext (show ∀ z, ant N k k z = z from by simp [ant]),tone,rate] using hasDerivAt_id' w
  · have hn := Complex.ofReal_ne_zero.mpr (rate_ne hN h)
    have hr := (((hasDerivAt_id' w).const_mul (rate N k i : ℂ)).cexp.div_const (rate N k i : ℂ))
    unfold ant
    simpa only [ite_eq_right h,tone,mul_one,mul_div_cancel_right₀ _ hn] using hr

def primitive (N : ℝ) (k : ℕ) (p : Poly) (w : ℂ) :=
  ∑ i ∈ range (p.natDegree+k+1), (p.coeff i : ℂ) * ant N k i w

theorem prim_deriv {N : ℝ} (hN : 0 < N) (k : ℕ) (p : Poly) (w : ℂ) :
    HasDerivAt (primitive N k p) (wave N k p w) w := by
  rw [wave_sum N k p (show p.natDegree < p.natDegree+k+1 by omega)]
  exact HasDerivAt.fun_sum (A:=fun i z => (p.coeff i : ℂ) * ant N k i z)
    (fun i _ => (ant_deriv hN k i w).const_mul (p.coeff i : ℂ))

theorem ant_im {N : ℝ} (hN : 0 < N) (k i : ℕ) (s t : ℝ) (ht : t=0 ∨ t=π*N) :
    (ant N k i (pt s t)).im = if i=k then t else 0 := by
  by_cases h : i=k
  · simp [ant,h]
  rw [ant,ite_eq_right h,ite_eq_right h,Complex.div_ofReal_im,tone,Complex.exp_im,
      Complex.im_ofReal_mul,pt_im]
  rcases ht with rfl|rfl
  · simp
  have hr : rate N k i * (π*N) = ((k:ℤ)-i : ℤ) * (π:ℝ) := by
    unfold rate
    push_cast
    field_simp
  rw [hr,Real.sin_int_mul_pi,mul_zero,zero_div]

theorem prim_endpoint {N : ℝ} (hN : 0 < N) (k : ℕ) (p : Poly) (s t : ℝ)
    (ht : t=0 ∨ t=π*N) : (primitive N k p (pt s t)).im = p.coeff k * t := by
  rw [primitive,Complex.im_sum]
  simp only [Complex.mul_im,Complex.intCast_im,Complex.intCast_re,zero_mul,add_zero,ant_im hN _ _ _ _ ht]
  rw [sum_eq_single_of_mem k (mem_range.mpr (by omega)),ite_eq_left rfl]
  intro i _ hi
  rw [ite_eq_right hi,mul_zero]

theorem extraction {N : ℝ} (hN : 0 < N) (k : ℕ) (p : Poly) (u : ℝ) :
    contour (wave N k p) N u = p.coeff k * (π*N) := by
  rw [contour_eq (prim_deriv hN k p) (wave_cont N k p),
    prim_endpoint hN _ _ _ _ (Or.inr rfl),prim_endpoint hN _ _ _ _ (Or.inl rfl),mul_zero,sub_zero]

theorem extract_positive {N u C : ℝ} {k : ℕ} {p : Poly} {f : ℂ → ℂ}
    (hN : 0 < N) (hC : 0 < C) (hf : f = fun w => (C:ℂ)*wave N k ((1-X)*p) w)
    (hp : 0 < contour f N u) : 0 < delta p k := by
  rw [hf,contour_scale,extraction hN] at hp
  have hp' := pos_of_mul_pos_left (pos_of_mul_pos_right hp hC.le)
    (mul_pos Real.pi_pos hN).le
  rw [delta,d,pow_one]
  exact_mod_cast hp'

end Narayana.Arc
