module

public import Narayana.HighWall
public import Narayana.Denominator

@[expose] public section

noncomputable section
namespace Narayana.Wing
open Finset Real MeasureTheory Arc
open scoped Topology

/-! The first harmonic of the logarithm suffices for the very long arc.
This avoids a case division at every rational angle. -/

variable {x t M u θ : ℝ} {m : ℕ}

theorem wall_lower_exp (hx : 0 < x) : 2*Real.exp (-x) ≤ wall x := by
  rw [wall_log hx]
  let f := fun y => Real.log (1+y) - Real.log (1-y) - 2*y
  have he : f 0 ≤ f (Real.exp (-x)) := by
    apply increasing (Real.exp_pos _).le
    intro y hy
    have hy₀ := hy.1
    have hy' := hy.2.trans_lt (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hx))
    have hm : 0 < 1-y := by linarith
    have hd := hasDerivAt_id' y
    refine ⟨_,(((hd.const_add 1).log (by linarith)).fun_sub
      ((hd.const_sub 1).log hm.ne')).fun_sub (hd.const_mul 2),?_⟩
    norm_num
    field_simp
    nlinarith
  simpa [f,sub_nonneg] using he

theorem first_harmonic (hx : 0 < x) (t : ℝ) :
    Real.exp (-x)*(1-cos (t*x)) ≤ ell t x := by
  have hs := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_one (t*x/2)) 2
  rw [sq_abs,one_pow] at hs
  have hh := log_chord (sq_nonneg _) hs (show 0 ≤ 1/sinh (x/2)^2 by positivity)
  rw [wall_sq hx,← mul_div_assoc,mul_one] at hh
  have he : 1-cos (t*x) = 2*sin (t*x/2)^2 := by
    rw [Real.sin_sq,show cos (t*x) = 2*cos (t*x/2)^2-1 by
      rw [← Real.cos_two_mul,show 2*(t*x/2)=t*x by ring]]
    ring
  rw [he,ell,osc,ratio,one_mul,div_pow,sq_abs,le_div_iff₀ (by norm_num)]
  linarith [mul_le_mul_of_nonneg_right (wall_lower_exp hx) (sq_nonneg (sin (t*x/2)))]

def spiral (M t : ℝ) := Complex.exp (pt (-(1/M)) (t/M))
def radius (M : ℝ) := Real.exp (-(1/M))
def remain (M t : ℝ) (j : ℕ) :=
  radius M ^ j * (radius M/(1-radius M)) -
    (spiral M t ^ j * (spiral M t/(1-spiral M t))).re

theorem rad_pos (M : ℝ) : 0 < radius M := Real.exp_pos _
theorem rad_lt (hM : 0 < M) : radius M < 1 :=
  Real.exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity))
theorem spiral_norm (M t : ℝ) : ‖spiral M t‖ = radius M := by
  rw [spiral,Complex.norm_exp,pt_re]; rfl

theorem rad_top (hM : 0 < M) : radius M/(1-radius M) ≤ M := by
  have hh : 0 < 1-radius M := sub_pos.mpr (rad_lt hM)
  have hv := Real.exp_pos (1/M)
  rw [div_le_iff₀ hh,radius,Real.exp_neg]
  field_simp
  linarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (1/M)) hM.le,
    mul_div_cancel₀ (1:ℝ) hM.ne']

theorem spiral_geom (hM : 0 < M) (t : ℝ) :
    0 < 1-radius M ∧ 1-radius M ≤ ‖1-spiral M t‖ := by
  refine ⟨sub_pos.mpr (rad_lt hM),?_⟩
  simpa [spiral_norm] using (norm_sub_norm_le (1:ℂ) (spiral M t))

theorem remain_upper (hM : 0 < M) (he : (m:ℝ) = u*M) (t : ℝ) :
    remain M t m ≤ 2*Real.exp (-u)*M := by
  have hn : radius M ^ m = Real.exp (-u) := by
    rw [radius,← Real.exp_natCast_mul,he]
    congr 1
    field_simp
  have hr := (rad_pos M).le
  obtain ⟨hp,hd⟩ := spiral_geom hM t
  have h₁ := rad_top hM
  have h₂ : ‖spiral M t/(1-spiral M t)‖ ≤ M := by
    rw [norm_div,spiral_norm]
    exact (div_le_div_of_nonneg_left hr hp hd).trans h₁
  have hh := Complex.abs_re_le_norm (spiral M t ^ m * (spiral M t/(1-spiral M t)))
  rw [norm_mul,norm_pow,spiral_norm,hn] at hh
  rw [remain,hn]
  linarith [(abs_le.mp hh).1,mul_le_mul_of_nonneg_left h₁ (Real.exp_pos (-u)).le,
    mul_le_mul_of_nonneg_left h₂ (Real.exp_pos (-u)).le]

theorem spiral_pow (M t : ℝ) (n : ℕ) :
    (spiral M t ^ n).re = radius M^n * cos (t*((n:ℝ)/M)) := by
  rw [spiral,radius,← Complex.exp_natCast_mul,← Real.exp_natCast_mul,Complex.exp_re,
    ← Complex.ofReal_natCast,Complex.re_ofReal_mul,Complex.im_ofReal_mul,pt_re,pt_im]
  rw [show (n:ℝ)*(t/M)=t*(n/M) by ring]

theorem geom_step {F : Type*} [Field F] {v : F} (h : 1-v ≠ 0) (n : ℕ) :
    v^n*(v/(1-v)) - v^(n+1)*(v/(1-v)) = v^(n+1) := by
  field_simp
  ring

theorem remain_step (hM : 0 < M) (t : ℝ) (j : ℕ) :
    remain M t j - remain M t (j+1) ≤ ell t (grid M j) := by
  obtain ⟨hp,hd⟩ := spiral_geom hM t
  have hz := norm_pos_iff.mp (hp.trans_le hd)
  have he := congrArg Complex.re (geom_step hz j)
  rw [Complex.sub_re,spiral_pow] at he
  refine le_trans ?_ (first_harmonic (grid_pos hM j) t)
  have hr : radius M ^ (j+1) = Real.exp (-grid M j) := by
    rw [radius,← Real.exp_natCast_mul,grid]; congr 1; ring
  rw [remain,remain,mul_sub,← hr,mul_one,grid]
  linarith [geom_step hp.ne' j]

end Narayana.Wing
