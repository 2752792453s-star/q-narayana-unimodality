module

public import Narayana.Transfer

@[expose] public section

noncomputable section
namespace Narayana.Wing
open Finset Real MeasureTheory Arc
open scoped Topology

/-! The decimal subdivisions only certify elementary scalar inequalities.
Each exponential is bounded with rational Taylor arithmetic. -/

theorem window1 : WindowBound 0.86 1.02 0.95389 0.76052 0.161 := by
  refine window_bound (x:=1.66531) (y:=0.60048) (z:=0.42318) (v:=0.17905) (w:=0.07579)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by apply exp_hi 1 <;> norm_num [taylor]) (by apply exp_lo 1 <;> norm_num [taylor])
    (by norm_num) (by apply exp_hi 2 <;> norm_num [taylor])
    (by apply exp_hi 2 <;> norm_num [taylor]) (by apply exp_lo 4 <;> norm_num [taylor])
    (by apply exp_hi 6 <;> norm_num [taylor]) (by norm_num)

theorem window2 : WindowBound 1.02 1.19 0.67965 0.63327 0.161 := by
  refine window_bound (x:=1.81305) (y:=0.55155) (z:=0.36061) (v:=0.13001) (w:=0.0469)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by apply exp_hi 1 <;> norm_num [taylor]) (by apply exp_lo 1 <;> norm_num [taylor])
    (by norm_num) (by apply exp_hi 2 <;> norm_num [taylor])
    (by apply exp_hi 2 <;> norm_num [taylor]) (by apply exp_lo 4 <;> norm_num [taylor])
    (by apply exp_hi 6 <;> norm_num [taylor]) (by norm_num)

theorem window3 : WindowBound 1.19 1.36 0.50237 0.52955 0.161 := by
  refine window_bound (x:=1.97389) (y:=0.5066) (z:=0.30424) (v:=0.09254) (w:=0.02817)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by apply exp_hi 1 <;> norm_num [taylor]) (by apply exp_lo 1 <;> norm_num [taylor])
    (by norm_num) (by apply exp_hi 2 <;> norm_num [taylor])
    (by apply exp_hi 2 <;> norm_num [taylor]) (by apply exp_lo 4 <;> norm_num [taylor])
    (by apply exp_hi 6 <;> norm_num [taylor]) (by norm_num)

theorem window4 : WindowBound 1.36 1.52 0.38751 0.44867 0.161 := by
  refine window_bound (x:=2.13829) (y:=0.46765) (z:=0.25668) (v:=0.06586) (w:=0.01692)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by apply exp_hi 1 <;> norm_num [taylor]) (by apply exp_lo 1 <;> norm_num [taylor])
    (by norm_num) (by apply exp_hi 2 <;> norm_num [taylor])
    (by apply exp_hi 2 <;> norm_num [taylor]) (by apply exp_lo 4 <;> norm_num [taylor])
    (by apply exp_hi 6 <;> norm_num [taylor]) (by norm_num)

theorem window5 : WindowBound 1.52 1.65 0.31818 0.39266 0.161 := by
  refine window_bound (x:=2.2819) (y:=0.43822) (z:=0.21873) (v:=0.04782) (w:=0.01048)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by apply exp_hi 1 <;> norm_num [taylor]) (by apply exp_lo 1 <;> norm_num [taylor])
    (by norm_num) (by apply exp_hi 2 <;> norm_num [taylor])
    (by apply exp_hi 2 <;> norm_num [taylor]) (by apply exp_lo 4 <;> norm_num [taylor])
    (by apply exp_hi 6 <;> norm_num [taylor]) (by norm_num)

theorem window6 : WindowBound 1.65 1.79 0.2602 0.34046 0.148 := by
  refine window_bound (x:=2.44735) (y:=0.40859) (z:=0.19206) (v:=0.03687) (w:=0.0071)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by apply exp_hi 1 <;> norm_num [taylor]) (by apply exp_lo 1 <;> norm_num [taylor])
    (by norm_num) (by apply exp_hi 2 <;> norm_num [taylor])
    (by apply exp_hi 2 <;> norm_num [taylor]) (by apply exp_lo 4 <;> norm_num [taylor])
    (by apply exp_hi 6 <;> norm_num [taylor]) (by norm_num)

theorem window7 : WindowBound 1.79 1.89 0.22671 0.30762 0.148 := by
  refine window_bound (x:=2.57283) (y:=0.38866) (z:=0.16698) (v:=0.02786) (w:=0.00467)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by apply exp_hi 1 <;> norm_num [taylor]) (by apply exp_lo 1 <;> norm_num [taylor])
    (by norm_num) (by apply exp_hi 2 <;> norm_num [taylor])
    (by apply exp_hi 2 <;> norm_num [taylor]) (by apply exp_lo 4 <;> norm_num [taylor])
    (by apply exp_hi 6 <;> norm_num [taylor]) (by norm_num)

theorem window8 : WindowBound 1.89 1.96 0.20639 0.28659 0.148 := by
  refine window_bound (x:=2.66447) (y:=0.3753) (z:=0.15109) (v:=0.02281) (w:=0.00346)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by apply exp_hi 1 <;> norm_num [taylor]) (by apply exp_lo 1 <;> norm_num [taylor])
    (by norm_num) (by apply exp_hi 2 <;> norm_num [taylor])
    (by apply exp_hi 2 <;> norm_num [taylor]) (by apply exp_lo 4 <;> norm_num [taylor])
    (by apply exp_hi 6 <;> norm_num [taylor]) (by norm_num)

theorem window9 : WindowBound 1.96 2 0.19577 0.27524 0.148 := by
  refine window_bound (x:=2.7183) (y:=0.36786) (z:=0.14087) (v:=0.01983) (w:=0.00281)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by apply exp_hi 1 <;> norm_num [taylor]) (by apply exp_lo 1 <;> norm_num [taylor])
    (by norm_num) (by apply exp_hi 2 <;> norm_num [taylor])
    (by apply exp_hi 2 <;> norm_num [taylor]) (by apply exp_lo 4 <;> norm_num [taylor])
    (by apply exp_hi 6 <;> norm_num [taylor]) (by norm_num)

variable {m a b : ℕ} {u M t : ℝ} (h : Close m a b u M)
include h

theorem Close.long_low (hu : u ≤ 1.65) (ht : π/u ≤ t) (ht' : t ≤ π*M) :
    0.161*m ≤ fall m a b u t := by
  rcases le_total u 1.02 with he | h1
  · exact window1.loss h h.low he ht ht'
  rcases le_total u 1.19 with he | h2
  · exact window2.loss h h1 he ht ht'
  rcases le_total u 1.36 with he | h3
  · exact window3.loss h h2 he ht ht'
  rcases le_total u 1.52 with he | h4
  · exact window4.loss h h3 he ht ht'
  exact window5.loss h h4 hu ht ht'

theorem Close.long_high (hu : 1.65 ≤ u) (ht : π/u ≤ t) (ht' : t ≤ π*M) :
    0.148*m ≤ fall m a b u t := by
  rcases le_total u 1.79 with he | h1
  · exact window6.loss h hu he ht ht'
  rcases le_total u 1.89 with he | h2
  · exact window7.loss h h1 he ht ht'
  rcases le_total u 1.96 with he | h3
  · exact window8.loss h h2 he ht ht'
  exact window9.loss h h3 h.high ht ht'

end Narayana.Wing
