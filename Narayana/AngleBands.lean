module

public import Narayana.GridHead

@[expose] public section

noncomputable section
namespace Narayana.Wing
open Finset Real MeasureTheory Arc
open scoped Topology

/-! The intervals between the small-frequency and long-arc estimates.
For π/u ≤ t ≤ j, the radius parameter is at least π/j. -/
variable {m a b : ℕ} {u M W t j q : ℝ}

theorem angle_lower (hu : 0 < u) (hl : π/u ≤ t) (ht : t ≤ j)
    (hj : 0 < j) (hq : q*j ≤ 3.14) : q ≤ u := by
  apply le_of_mul_le_mul_right _ hj
  linarith [(div_le_iff₀ hu).mp hl,mul_le_mul_of_nonneg_right ht hu.le,Real.pi_gt_d2]

/- The same clipping argument applies when the remaining interval
starts at π/u or, for large u, at a later frequency. -/
set_option maxHeartbeats 8000000 in
theorem Scale.bridge_from {l : ℝ} (r : Scale m a b u M) (hu : 2 ≤ u)
    (hl : π/u ≤ l) (hz : 0.48 ≤ l) (hq : l ≤ π)
    (hw : W ≤ 13*M) (hf : Continuous (pathValue m a b u M)) :
    -0.14 ≤ area (pathValue m a b u M) W l π := by
  have hh := r.wide
  have B : Bands m a b u M W M 21 0.787 l π :=
    ⟨hf,hh,by norm_num,r.Mp,root_bound (by norm_num) hh (by norm_num) hw (by norm_num),
      by norm_num,by linarith,hq⟩
  have e1 := B.piece (i:=0.48) (j:=0.54) (C:=1.137) (d:=0.155) (s:=0.03861941) (e:=0.0436)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by apply exp_hi 4 <;> norm_num [taylor]) (by norm_num)
    (fun _ hl' hq' ht ht' => r.head_loss hu (c:=2) (z:=0.48) (g₁:=0.0941) (g₂:=0.0715)
      (q:=5.814) (s:=0.00299) (by norm_num) (by norm_num) (by norm_num) ht
      (by linarith only [ht',hq',Real.pi_gt_d2])
      (column_cert (r:=0.4553) (by norm_num) (by norm_num) sh_one (by norm_num)
        (by apply exp_hi 2 <;> norm_num [taylor]))
      (column_cert (r:=0.3924) (by norm_num) (by norm_num) sh_two (by norm_num)
        (by apply exp_hi 2 <;> norm_num [taylor]))
      (by norm_num) (by norm_num) (angle_lower r.up (hl.trans hl') ht' (by norm_num) (by norm_num))
      (by apply exp_hi 6 <;> norm_num [taylor]) (by norm_num))
  have e2 := B.piece (i:=0.54) (j:=0.61) (C:=1.172) (d:=0.1859) (s:=0.02018329) (e:=0.0274)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by apply exp_hi 4 <;> norm_num [taylor]) (by norm_num)
    (fun _ hl' hq' ht ht' => r.head_loss hu (c:=2) (z:=0.54) (g₁:=0.1159) (g₂:=0.0873)
      (q:=5.147) (s:=0.00582) (by norm_num) (by norm_num) (by norm_num) ht
      (by linarith only [ht',hq',Real.pi_gt_d2])
      (column_cert (r:=0.5109) (by norm_num) (by norm_num) sh_one (by norm_num)
        (by apply exp_hi 2 <;> norm_num [taylor]))
      (column_cert (r:=0.4368) (by norm_num) (by norm_num) sh_two (by norm_num)
        (by apply exp_hi 2 <;> norm_num [taylor]))
      (by norm_num) (by norm_num) (angle_lower r.up (hl.trans hl') ht' (by norm_num) (by norm_num))
      (by apply exp_hi 6 <;> norm_num [taylor]) (by norm_num))
  have e3 := B.piece (i:=0.61) (j:=0.7) (C:=1.221) (d:=0.2195) (s:=0.00996676) (e:=0.0182)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by apply exp_hi 5 <;> norm_num [taylor]) (by norm_num)
    (fun _ hl' hq' ht ht' => r.head_loss hu (c:=2) (z:=0.61) (g₁:=0.1429) (g₂:=0.1062)
      (q:=4.485) (s:=0.01128) (by norm_num) (by norm_num) (by norm_num) ht
      (by linarith only [ht',hq',Real.pi_gt_d2])
      (column_cert (r:=0.5752) (by norm_num) (by norm_num) sh_one (by norm_num)
        (by apply exp_hi 2 <;> norm_num [taylor]))
      (column_cert (r:=0.4865) (by norm_num) (by norm_num) sh_two (by norm_num)
        (by apply exp_hi 2 <;> norm_num [taylor]))
      (by norm_num) (by norm_num) (angle_lower r.up (hl.trans hl') ht' (by norm_num) (by norm_num))
      (by apply exp_hi 5 <;> norm_num [taylor]) (by norm_num))
  have e4 := B.piece (i:=0.7) (j:=0.81) (C:=1.287) (d:=0.2594) (s:=0.0043118) (e:=0.0101)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by apply exp_hi 6 <;> norm_num [taylor]) (by norm_num)
    (fun _ hl' hq' ht ht' => r.head_loss hu (c:=2) (z:=0.7) (g₁:=0.1793) (g₂:=0.1306)
      (q:=3.876) (s:=0.02074) (by norm_num) (by norm_num) (by norm_num) ht
      (by linarith only [ht',hq',Real.pi_gt_d2])
      (column_cert (r:=0.6568) (by norm_num) (by norm_num) sh_one (by norm_num)
        (by apply exp_hi 2 <;> norm_num [taylor]))
      (column_cert (r:=0.5466) (by norm_num) (by norm_num) sh_two (by norm_num)
        (by apply exp_hi 2 <;> norm_num [taylor]))
      (by norm_num) (by norm_num) (angle_lower r.up (hl.trans hl') ht' (by norm_num) (by norm_num))
      (by apply exp_hi 4 <;> norm_num [taylor]) (by norm_num))
  have e5 := B.piece (i:=0.81) (j:=0.96) (C:=1.387) (d:=0.2973) (s:=0.00194538) (e:=0.0067)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by apply exp_hi 7 <;> norm_num [taylor]) (by norm_num)
    (fun _ hl' hq' ht ht' => r.head_loss hu (c:=2) (z:=0.81) (g₁:=0.2253) (g₂:=0.1596)
      (q:=3.27) (s:=0.03801) (by norm_num) (by norm_num) (by norm_num) ht
      (by linarith only [ht',hq',Real.pi_gt_d2])
      (column_cert (r:=0.7546) (by norm_num) (by norm_num) sh_one (by norm_num)
        (by apply exp_hi 2 <;> norm_num [taylor]))
      (column_cert (r:=0.6134) (by norm_num) (by norm_num) sh_two (by norm_num)
        (by apply exp_hi 2 <;> norm_num [taylor]))
      (by norm_num) (by norm_num) (angle_lower r.up (hl.trans hl') ht' (by norm_num) (by norm_num))
      (by apply exp_hi 4 <;> norm_num [taylor]) (by norm_num))
  have e6 := B.piece (i:=0.96) (j:=1.13) (C:=1.509) (d:=0.3445) (s:=0.00072199) (e:=0.0031)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by apply exp_hi 8 <;> norm_num [taylor]) (by norm_num)
    (fun _ hl' hq' ht ht' => r.head_loss hu (c:=2) (z:=0.96) (g₁:=0.2888) (g₂:=0.1951)
      (q:=2.778) (s:=0.06217) (by norm_num) (by norm_num) (by norm_num) ht
      (by linarith only [ht',hq',Real.pi_gt_d2])
      (column_cert (r:=0.8842) (by norm_num) (by norm_num) sh_one (by norm_num)
        (by apply exp_hi 2 <;> norm_num [taylor]))
      (column_cert (r:=0.6909) (by norm_num) (by norm_num) sh_two (by norm_num)
        (by apply exp_hi 2 <;> norm_num [taylor]))
      (by norm_num) (by norm_num) (angle_lower r.up (hl.trans hl') ht' (by norm_num) (by norm_num))
      (by apply exp_hi 3 <;> norm_num [taylor]) (by norm_num))
  have e7 := B.piece (i:=1.13) (j:=1.36) (C:=1.689) (d:=0.3669) (s:=0.00045107) (e:=0.0029)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by apply exp_hi 8 <;> norm_num [taylor]) (by norm_num)
    (fun _ hl' hq' ht ht' => r.head_loss hu (c:=2) (z:=1.13) (g₁:=0.3589) (g₂:=0.2261)
      (q:=2.308) (s:=0.09947) (by norm_num) (by norm_num) (by norm_num) ht
      (by linarith only [ht',hq',Real.pi_gt_d2])
      (column_cert (r:=1.0247) (by norm_num) (by norm_num) sh_one (by norm_num)
        (by apply exp_hi 2 <;> norm_num [taylor]))
      (column_cert (r:=0.7563) (by norm_num) (by norm_num) sh_two (by norm_num)
        (by apply exp_hi 2 <;> norm_num [taylor]))
      (by norm_num) (by norm_num) (angle_lower r.up (hl.trans hl') ht' (by norm_num) (by norm_num))
      (by apply exp_hi 3 <;> norm_num [taylor]) (by norm_num))
  have e8 := B.piece (i:=1.36) (j:=1.56) (C:=1.853) (d:=0.4027) (s:=0.00021269) (e:=0.0014)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by apply exp_hi 9 <;> norm_num [taylor]) (by norm_num)
    (fun _ hl' hq' ht ht' => r.head_loss hu (c:=2) (z:=1.36) (g₁:=0.447) (g₂:=0.2472)
      (q:=2.012) (s:=0.13373) (by norm_num) (by norm_num) (by norm_num) ht
      (by linarith only [ht',hq',Real.pi_gt_d2])
      (column_cert (r:=1.2022) (by norm_num) (by norm_num) sh_one (by norm_num)
        (by apply exp_hi 2 <;> norm_num [taylor]))
      (column_cert (r:=0.7999) (by norm_num) (by norm_num) sh_two (by norm_num)
        (by apply exp_hi 2 <;> norm_num [taylor]))
      (by norm_num) (by norm_num) (angle_lower r.up (hl.trans hl') ht' (by norm_num) (by norm_num))
      (by apply exp_hi 3 <;> norm_num [taylor]) (by norm_num))
  have e9 := B.piece (i:=1.56) (j:=2.09) (C:=2.317) (d:=0.4148) (s:=0.00016497) (e:=0.0034)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by apply exp_hi 9 <;> norm_num [taylor]) (by norm_num)
    (fun _ hl' hq' ht ht' => r.head_loss hu (c:=1.5) (z:=1.56) (g₁:=0.5153) (g₂:=0.395)
      (q:=2) (s:=0.13534) (by norm_num) (by norm_num) (by norm_num) ht
      (by linarith only [ht',hq',Real.pi_gt_d2])
      (column_cert (r:=1.3427) (by norm_num) (by norm_num) sh_one (by norm_num)
        (by apply exp_hi 2 <;> norm_num [taylor]))
      (column_cert (r:=1.0972) (by norm_num) (by norm_num) sh_mid (by norm_num)
        (by apply exp_hi 2 <;> norm_num [taylor]))
      (by norm_num) (by norm_num) hu
      (by apply exp_hi 2 <;> norm_num [taylor]) (by norm_num))
  have e10 := B.piece (i:=2.09) (j:=2.45) (C:=2.647) (d:=0.3471) (s:=0.00068363) (e:=0.0108)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by apply exp_hi 8 <;> norm_num [taylor]) (by norm_num)
    (fun _ hl' hq' ht ht' => r.head_loss hu (c:=1) (z:=2.09) (g₁:=0.6516) (g₂:=0.6516)
      (q:=2) (s:=0.13534) (by norm_num) (by norm_num) (by norm_num) ht
      (by linarith only [ht',hq',Real.pi_gt_d2])
      (column_cert (r:=1.6375) (by norm_num) (by norm_num) sh_one (by norm_num)
        (by apply exp_hi 2 <;> norm_num [taylor]))
      (column_cert (r:=1.6375) (by norm_num) (by norm_num) sh_one (by norm_num)
        (by apply exp_hi 2 <;> norm_num [taylor]))
      (by norm_num) (by norm_num) hu
      (by apply exp_hi 2 <;> norm_num [taylor]) (by norm_num))
  have e11 := B.piece (i:=2.45) (j:=3.15) (C:=3.305) (d:=0.3981) (s:=0.00023426) (e:=0.009)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by apply exp_hi 9 <;> norm_num [taylor]) (by norm_num)
    (fun _ hl' hq' ht ht' => r.head_loss hu (c:=1) (z:=2.45) (g₁:=0.7051) (g₂:=0.7051)
      (q:=2) (s:=0.13534) (by norm_num) (by norm_num) (by norm_num) ht
      (by linarith only [ht',hq',Real.pi_gt_d2])
      (column_cert (r:=1.7598) (by norm_num) (by norm_num) sh_one (by norm_num)
        (by apply exp_hi 2 <;> norm_num [taylor]))
      (column_cert (r:=1.7598) (by norm_num) (by norm_num) sh_one (by norm_num)
        (by apply exp_hi 2 <;> norm_num [taylor]))
      (by norm_num) (by norm_num) hu
      (by apply exp_hi 2 <;> norm_num [taylor]) (by norm_num))
  have result := e1
  replace result := add_le_add result e2
  rw [area_add hf] at result
  replace result := add_le_add result e3
  rw [area_add hf] at result
  replace result := add_le_add result e4
  rw [area_add hf] at result
  replace result := add_le_add result e5
  rw [area_add hf] at result
  replace result := add_le_add result e6
  rw [area_add hf] at result
  replace result := add_le_add result e7
  rw [area_add hf] at result
  replace result := add_le_add result e8
  rw [area_add hf] at result
  replace result := add_le_add result e9
  rw [area_add hf] at result
  replace result := add_le_add result e10
  rw [area_add hf] at result
  replace result := add_le_add result e11
  rw [area_add hf] at result
  have eq : clip l π 0.48 = l := by rw [clip,max_eq_left hz,min_eq_right hq]
  rw [eq,clip_right hq Real.pi_lt_d2.le] at result
  linarith only [result]

theorem Scale.bridge (r : Scale m a b u M) (hu : 2 ≤ u) (hu' : u ≤ 6.5)
    (hw : W ≤ 13*M) (hf : Continuous (pathValue m a b u M)) :
    -0.14 ≤ area (pathValue m a b u M) W (π/u) π := by
  apply r.bridge_from hu le_rfl _ _ hw hf
  · exact (le_div_iff₀ r.up).mpr (by linarith [Real.pi_gt_d2])
  · exact (div_le_iff₀ r.up).mpr (by nlinarith [Real.pi_pos])

theorem Scale.wide_bridge (r : Scale m a b u M) (hu' : 6.5 ≤ u)
    (hf : Continuous (pathValue m a b u M)) :
    -0.14 ≤ area (pathValue m a b u M) (12*M) 0.7 π := by
  apply r.bridge_from (by linarith) _ (by norm_num) (by linarith [Real.pi_gt_three])
    (by linarith [r.Mp]) hf
  exact (div_le_iff₀ r.up).mpr (by linarith [Real.pi_lt_d2])

end Narayana.Wing
