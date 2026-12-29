module

public import Narayana.LiftAngle
public import Narayana.OuterRadius

@[expose] public section

noncomputable section
namespace Narayana.Wing
open Finset Real MeasureTheory Arc
open scoped Topology

/-! Real and imaginary components of the normalised product at a saddle. -/
variable {m a b k : ℕ} {u M : ℝ}

def amp (M t : ℝ) := sh (1/M) (pt 1 t) / sh (1/M) 1
def fall (m a b : ℕ) (u t : ℝ) := bracket m a b u (ell t)
def phase (m a b : ℕ) (u t : ℝ) :=
  -bracket m a b u (fun x => angle x t) - radial m a b u*t
def pathValue (m a b : ℕ) (u M t : ℝ) :=
  amp M t * Complex.exp (pt (-fall m a b u t) (phase m a b u t))

theorem scaled_pair (u x y : ℝ) (w : ℂ) :
    pair x y (u*w) = pair (u*x) (u*y) w := by
  unfold pair sh
  push_cast
  rw [show (y:ℂ)*(u*w)=u*y*w by ring,show (x:ℂ)*(u*w)=u*x*w by ring]

theorem Scale.scaled (r : Scale m a b u M) (w : ℂ) (hw : 0 < w.re) :
    center M (D m a b) (P m a b) w =
      ∏ i ∈ keys m b, pair (xx m u i) (yy m a b u i) w := by
  have hu := r.up
  have hM := r.Mp
  have hu' := Complex.ofReal_ne_zero.mpr hu.ne'
  have hM' := Complex.ofReal_ne_zero.mpr hM.ne'
  have hp : 0 < ((u:ℂ)*w).re := by rw [Complex.re_ofReal_mul]; positivity
  have e : (m:ℂ) = (u:ℂ)*M := by exact_mod_cast r.eq
  rw [show center M (D m a b) (P m a b) w = H m a b (u*w) by
    unfold H center qAt
    push_cast
    rw [e,show (D m a b:ℂ)*(u*w)/(2*(u*M))=D m a b*w/(2*M) by field_simp,
      show -(u*w)/(u*M) = -w/M by field_simp],H,P_pairs r.toBase.mp hp r.toBase.bm]
  exact prod_congr rfl fun _ _ => scaled_pair _ _ _ _

theorem pair_polar {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (t : ℝ) :
    pair x y (pt 1 t)/pair x y 1 =
      Complex.exp (pt (ell t y-ell t x) (angle y t-angle x t)) := by
  rw [pair,pair,div_div_div_comm,one_polar hx,one_polar hy,← Complex.exp_sub]
  unfold pt
  push_cast
  congr 1
  ring

theorem Scale.product (r : Scale m a b u M) (t : ℝ) :
    center M (D m a b) (P m a b) (pt 1 t) / center M (D m a b) (P m a b) 1 =
      Complex.exp (pt (-fall m a b u t) (-bracket m a b u (fun x => angle x t))) := by
  rw [r.scaled _ (by simp),r.scaled _ (by simp),← prod_div_distrib]
  let f := fun i => pt (ell t (yy m a b u i)-ell t (xx m u i))
    (angle (yy m a b u i) t-angle (xx m u i) t)
  have he : pt (-fall m a b u t) (-bracket m a b u (fun x => angle x t)) =
      ∑ i ∈ keys m b, f i := by
    unfold fall bracket f pt
    push_cast
    simp only [← Finset.sum_neg_distrib,neg_sub,Finset.sum_add_distrib,Finset.sum_mul]
  rw [he,Complex.exp_sum]
  exact prod_congr rfl fun i hi => pair_polar
    (r.toBase.xpos r.up hi) (r.toBase.ypos r.up hi) t

theorem pref_amp (hM : 0 < M) (t : ℝ) :
    pref M (pt 1 t) / pref M 1 = amp M t := by
  have he (w : ℂ) : pref M w = 2*M*sh (1/M) w := by
    rw [pref,sh]
    push_cast
    congr 2
    ring
  rw [he,he,mul_div_mul_left _ _ (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hM.ne'))]
  rfl

theorem Scale.offset_eq (r : Scale m a b u M) (k : ℕ) :
    u*offset m (D m a b) k = offset M (D m a b) k := by
  have hu := r.up
  have hM := r.Mp
  rw [offset,offset,r.eq]
  field_simp

theorem Scale.path_eq (r : Scale m a b u M)
    (he : radial m a b u = u*offset m (D m a b) k) (t : ℝ) :
    pathValue m a b u M t =
      kernel M 1 (offset M (D m a b) k) (center M (D m a b) (P m a b)) (pt 1 t) / pref M 1 := by
  rw [pathValue,phase,he,r.offset_eq,← pref_amp r.Mp,kernel,Complex.ofReal_one,r.product]
  rw [show pt (-fall m a b u t) (-bracket m a b u (fun x => angle x t) -
      offset M (D m a b) k*t) =
      pt (-fall m a b u t) (-bracket m a b u (fun x => angle x t)) +
      -(offset M (D m a b) k:ℂ)*(pt 1 t-1) by unfold pt; push_cast; ring,Complex.exp_add]
  ring

theorem Scale.path_cont (r : Scale m a b u M)
    (he : radial m a b u = u*offset m (D m a b) k) :
    Continuous (pathValue m a b u M) := by
  rw [show pathValue m a b u M = _ from funext (r.path_eq he)]
  exact (kernel_cont.comp (pt_cont_v _)).div_const _

theorem Scale.extract (r : Scale m a b u M)
    (he : radial m a b u = u*offset m (D m a b) k)
    (hp : 0 < ∫ t in (0:ℝ)..π*M, (pathValue m a b u M t).re) :
    0 < delta (P m a b) k := by
  have hM := r.Mp
  let C := M*Real.exp (offset M (D m a b) k*1)/axis M (D m a b) (P m a b) 1
  let B := 2*M*sinh (1/(2*M))
  have hc : 0 < C := div_pos (by positivity) (axis_pos (P_shape _ _ _) (by simp [P_const]))
  have hb : 0 < B := mul_pos (by positivity) (Real.sinh_pos_iff.mpr (by positivity))
  have hb' : pref M 1 = (B:ℂ) := by unfold pref B; push_cast; rfl
  let p := (1-Polynomial.X)*(P m a b)
  have eq (t : ℝ) : (pathValue m a b u M t).re = C/B*(wave M k p (pt 1 t)).re := by
    rw [r.path_eq he t,kernel_wave (center_axis M (D m a b) (P m a b) 1),hb',
      Complex.div_ofReal_re,Complex.re_ofReal_mul,div_mul_eq_mul_div C B]
  simp_rw [eq] at hp
  rw [intervalIntegral.integral_const_mul] at hp
  change 0 < C/B * vert (wave M k p) 1 0 (π*M) at hp
  rw [vert_eq (prim_deriv hM k p) (wave_cont _ _ _),prim_endpoint hM _ _ _ _ (Or.inr rfl),
    prim_endpoint hM _ _ _ _ (Or.inl rfl),mul_zero,sub_zero] at hp
  have hx := pos_of_mul_pos_left (pos_of_mul_pos_right hp (div_nonneg hc.le hb.le))
    (mul_pos Real.pi_pos hM).le
  have hy : 0 < p.coeff k := by exact_mod_cast hx
  simpa only [delta,d,pow_one] using hy

end Narayana.Wing
