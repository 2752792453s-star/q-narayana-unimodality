module

public import Narayana.GeometricArc

@[expose] public section

noncomputable section
namespace Narayana.Wing
open Finset Real MeasureTheory Arc
open scoped Topology

/-! The full long arc in both remaining regimes. -/
variable {m a b : ℕ} {u M W t : ℝ}

theorem Scale.remote (r : Scale m a b u M) (hu : 2 ≤ u) (hw : W ≤ 13*M)
    (hf : Continuous (pathValue m a b u M)) :
    -0.035 ≤ area (pathValue m a b u M) W π (π*M) := by
  have hm := r.wide
  have hp := r.Mp
  have ht : π ≤ π*M := le_mul_of_one_le_right Real.pi_pos.le (by linarith)
  have he : 1+π*M ≤ 3.2*M := by
    linarith [mul_le_mul_of_nonneg_right Real.pi_lt_d4.le hp.le]
  rcases le_total u 2.1 with h1 | h1
  · have hM : 51 ≤ M := by
      linarith [mul_le_mul_of_nonneg_right h1 hp.le,r.toBase.mbig,r.eq]
    have hh : Bands m a b u M W M 51 0.505 π (π*M) :=
      ⟨hf,hM,by norm_num,hp,root_bound (by norm_num) hM (by norm_num) hw (by norm_num),
        by norm_num,Real.pi_pos.le,ht⟩
    exact hh.outer (s:=0.0000000402) (d:=0.334) (by norm_num) he (by norm_num)
      (by apply exp_hi 18 <;> norm_num [taylor]) (by norm_num)
      (fun _ => r.harmonic hu hu (s:=0.1354)
        (by apply exp_hi 2 <;> norm_num [taylor]) (by norm_num))
  rcases le_total u 2.5 with h2 | h2
  · have hM : 43 ≤ M := by
      linarith [mul_le_mul_of_nonneg_right h2 hp.le,r.toBase.mbig,r.eq]
    have hh : Bands m a b u M W M 43 0.55 π (π*M) :=
      ⟨hf,hM,by norm_num,hp,root_bound (by norm_num) hM (by norm_num) hw (by norm_num),
        by norm_num,Real.pi_pos.le,ht⟩
    exact hh.outer (s:=0.0000000622) (d:=0.386) (by norm_num) he (by norm_num)
      (by apply exp_hi 17 <;> norm_num [taylor]) (by norm_num)
      (fun _ => r.harmonic hu h1 (s:=0.1225)
        (by apply exp_hi 3 <;> norm_num [taylor]) (by norm_num))
  rcases le_total u 3.35 with h3 | h3
  · have hM : 32 ≤ M := by
      linarith [mul_le_mul_of_nonneg_right h3 hp.le,r.toBase.mbig,r.eq]
    have hh : Bands m a b u M W M 32 0.638 π (π*M) :=
      ⟨hf,hM,by norm_num,hp,root_bound (by norm_num) hM (by norm_num) hw (by norm_num),
        by norm_num,Real.pi_pos.le,ht⟩
    exact hh.outer (s:=0.0000000244) (d:=0.548) (by norm_num) he (by norm_num)
      (by apply exp_hi 18 <;> norm_num [taylor]) (by norm_num)
      (fun _ => r.harmonic hu h2 (s:=0.0821)
        (by apply exp_hi 3 <;> norm_num [taylor]) (by norm_num))
  have hh : Bands m a b u M W M 21 0.787 π (π*M) :=
    ⟨hf,hm,by norm_num,hp,root_bound (by norm_num) hm (by norm_num) hw (by norm_num),
      by norm_num,Real.pi_pos.le,ht⟩
  exact hh.outer (s:=0.0000001907) (d:=0.737) (by norm_num) he (by norm_num)
    (by apply exp_hi 16 <;> norm_num [taylor]) (by norm_num)
    (fun _ => r.harmonic hu h3 (s:=0.0351)
      (by apply exp_hi 4 <;> norm_num [taylor]) (by norm_num))

end Narayana.Wing
