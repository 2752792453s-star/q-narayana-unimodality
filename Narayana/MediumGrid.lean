module

public import Narayana.MediumCells

@[expose] public section

noncomputable section
namespace Narayana.Wing
open Finset Real MeasureTheory Arc
open scoped Topology

/-! Certified bounds at the endpoints of each of the eight u-intervals.
The two decimal inputs to each step enclose the corresponding exponentials
from above and below. Both enclosures are proved from Taylor bounds. -/

namespace Medium

local macro "check_gap " w:ident x:term:max y:term:max n:num k:num : tactic =>
  `(tactic|
    (unfold $w
     refine ⟨by norm_num, gap $x $y ?_ ?_ ?_ ?_ ?_ ?_⟩
     · norm_num [upper]
     · norm_num [lower]
     · norm_num
     · apply exp_hi $n <;> norm_num [upper, taylor]
     · apply exp_lo $k <;> norm_num [lower, taylor]
     · norm_num [upper, lower, rat]))

def weights0 : ℕ → ℝ
  | 0 => 0.271
  | 1 => 0.302
  | 2 => 0.328
  | 3 => 0.35
  | 4 => 0.367
  | 5 => 0.38
  | 6 => 0.389
  | 7 => 0.393
  | 8 => 0.394
  | 9 => 0.391
  | 10 => 0.386
  | _ => 0.377

set_option maxHeartbeats 7000000 in
theorem table0 : Table 2 2.04 0.7225 weights0 := by
  constructor
  · intro i hi
    interval_cases i
    · check_gap weights0 1.099052 2.718273 1 2
    · check_gap weights0 1.196557 2.954502 1 2
    · check_gap weights0 1.302711 3.21126 1 2
    · check_gap weights0 1.418284 3.490332 1 2
    · check_gap weights0 1.54411 3.793656 1 2
    · check_gap weights0 1.681099 4.12334 1 2
    · check_gap weights0 1.830241 4.481675 1 2
    · check_gap weights0 1.992615 4.871151 1 2
    · check_gap weights0 2.169394 5.294474 1 3
    · check_gap weights0 2.361856 5.754585 2 3
    · check_gap weights0 2.571393 6.254682 2 3
    · check_gap weights0 2.799519 6.798239 2 3
  · norm_num
  · norm_num
  · norm_num [sum_range_succ, weights0, cost, upper]
  · norm_num [sum_range_succ, weights0, cost, upper]

def weights1 : ℕ → ℝ
  | 0 => 0.28
  | 1 => 0.311
  | 2 => 0.336
  | 3 => 0.357
  | 4 => 0.373
  | 5 => 0.384
  | 6 => 0.39
  | 7 => 0.392
  | 8 => 0.39
  | 9 => 0.385
  | 10 => 0.376
  | _ => 0.365

set_option maxHeartbeats 7000000 in
theorem table1 : Table 2.04 2.15 0.7225 weights1 := by
  constructor
  · intro i hi
    interval_cases i
    · check_gap weights1 1.104663 2.773186 1 2
    · check_gap weights1 1.20819 3.019215 1 2
    · check_gap weights1 1.32142 3.287071 1 2
    · check_gap weights1 1.445262 3.57869 1 2
    · check_gap weights1 1.580709 3.896181 1 2
    · check_gap weights1 1.728851 4.241839 1 2
    · check_gap weights1 1.890876 4.618162 1 2
    · check_gap weights1 2.068086 5.027872 1 3
    · check_gap weights1 2.261904 5.47393 2 3
    · check_gap weights1 2.473886 5.959562 2 3
    · check_gap weights1 2.705735 6.488276 2 3
    · check_gap weights1 2.959312 7.063897 2 3
  · norm_num
  · norm_num
  · norm_num [sum_range_succ, weights1, cost, upper]
  · norm_num [sum_range_succ, weights1, cost, upper]

def weights2 : ℕ → ℝ
  | 0 => 0.305
  | 1 => 0.335
  | 2 => 0.36
  | 3 => 0.378
  | 4 => 0.39
  | 5 => 0.396
  | 6 => 0.397
  | 7 => 0.393
  | 8 => 0.385
  | 9 => 0.373
  | 10 => 0.358
  | _ => 0.341

set_option maxHeartbeats 7000000 in
theorem table2 : Table 2.15 2.4 0.7225 weights2 := by
  constructor
  · intro i hi
    interval_cases i
    · check_gap weights2 1.117523 2.929984 1 2
    · check_gap weights2 1.235054 3.204577 1 2
    · check_gap weights2 1.364945 3.504905 1 2
    · check_gap weights2 1.508498 3.83338 1 2
    · check_gap weights2 1.667148 4.192638 1 2
    · check_gap weights2 1.842483 4.585566 1 2
    · check_gap weights2 2.036259 5.015318 1 3
    · check_gap weights2 2.250414 5.485346 2 3
    · check_gap weights2 2.487092 5.999425 2 3
    · check_gap weights2 2.748662 6.561682 2 3
    · check_gap weights2 3.037741 7.176633 2 3
    · check_gap weights2 3.357223 7.849216 2 3
  · norm_num
  · norm_num
  · norm_num [sum_range_succ, weights2, cost, upper]
  · norm_num [sum_range_succ, weights2, cost, upper]

def weights3 : ℕ → ℝ
  | 0 => 0.361
  | 1 => 0.391
  | 2 => 0.413
  | 3 => 0.425
  | 4 => 0.428
  | 5 => 0.424
  | 6 => 0.413
  | 7 => 0.397
  | 8 => 0.376
  | 9 => 0.352
  | 10 => 0.326
  | _ => 0.298

set_option maxHeartbeats 7000000 in
theorem table3 : Table 2.4 2.88 0.7225 weights3 := by
  constructor
  · intro i hi
    interval_cases i
    · check_gap weights3 1.142635 3.320106 1 2
    · check_gap weights3 1.288317 3.669285 1 2
    · check_gap weights3 1.452573 4.055187 1 2
    · check_gap weights3 1.637772 4.481675 1 2
    · check_gap weights3 1.846582 4.953017 1 2
    · check_gap weights3 2.082016 5.47393 1 3
    · check_gap weights3 2.347466 6.049629 2 3
    · check_gap weights3 2.646761 6.685874 2 3
    · check_gap weights3 2.984214 7.389033 2 3
    · check_gap weights3 3.364692 8.166145 2 3
    · check_gap weights3 3.79368 9.024986 2 3
    · check_gap weights3 4.277362 9.974152 2 3
  · norm_num
  · norm_num
  · norm_num [sum_range_succ, weights3, cost, upper]
  · norm_num [sum_range_succ, weights3, cost, upper]

def weights4 : ℕ → ℝ
  | 0 => 0.466
  | 1 => 0.494
  | 2 => 0.506
  | 3 => 0.503
  | 4 => 0.487
  | 5 => 0.462
  | 6 => 0.429
  | 7 => 0.391
  | 8 => 0.351
  | 9 => 0.31
  | 10 => 0.27
  | _ => 0.232

set_option maxHeartbeats 7000000 in
theorem table4 : Table 2.88 3.66 0.7225 weights4 := by
  constructor
  · intro i hi
    interval_cases i
    · check_gap weights4 1.184651 4.220683 1 2
    · check_gap weights4 1.379813 4.758806 1 2
    · check_gap weights4 1.607126 5.365539 1 3
    · check_gap weights4 1.871888 6.049629 1 3
    · check_gap weights4 2.180268 6.820938 1 3
    · check_gap weights4 2.53945 7.690586 2 3
    · check_gap weights4 2.957806 8.671111 2 3
    · check_gap weights4 3.445082 9.776651 2 3
    · check_gap weights4 4.012633 11.023143 2 3
    · check_gap weights4 4.673684 12.428559 2 4
    · check_gap weights4 5.443638 14.013161 3 4
    · check_gap weights4 6.340436 15.799795 3 4
  · norm_num
  · norm_num
  · norm_num [sum_range_succ, weights4, cost, upper]
  · norm_num [sum_range_succ, weights4, cost, upper]

def weights5 : ℕ → ℝ
  | 0 => 0.62
  | 1 => 0.636
  | 2 => 0.626
  | 3 => 0.595
  | 4 => 0.549
  | 5 => 0.493
  | 6 => 0.432
  | 7 => 0.37
  | 8 => 0.311
  | 9 => 0.257
  | 10 => 0.209
  | _ => 0.167

set_option maxHeartbeats 7000000 in
theorem table5 : Table 3.66 4.59 0.7225 weights5 := by
  constructor
  · intro i hi
    interval_cases i
    · check_gap weights5 1.23677 6.233867 1 3
    · check_gap weights5 1.497435 7.26085 1 3
    · check_gap weights5 1.813037 8.457021 1 3
    · check_gap weights5 2.195156 9.850251 1 3
    · check_gap weights5 2.657812 11.473006 2 4
    · check_gap weights5 3.217978 13.363097 2 4
    · check_gap weights5 3.896205 15.564567 2 4
    · check_gap weights5 4.717378 18.128712 2 4
    · check_gap weights5 5.711622 21.115281 3 4
    · check_gap weights5 6.915416 24.593864 3 5
    · check_gap weights5 8.372923 28.645518 3 5
    · check_gap weights5 10.137618 33.364651 3 5
  · norm_num
  · norm_num
  · norm_num [sum_range_succ, weights5, cost, upper]
  · norm_num [sum_range_succ, weights5, cost, upper]

def weights6 : ℕ → ℝ
  | 0 => 0.758
  | 1 => 0.747
  | 2 => 0.701
  | 3 => 0.631
  | 4 => 0.547
  | 5 => 0.459
  | 6 => 0.374
  | 7 => 0.297
  | 8 => 0.231
  | 9 => 0.176
  | 10 => 0.132
  | _ => 0.097

set_option maxHeartbeats 7000000 in
theorem table6 : Table 4.59 5.64 0.469 weights6 := by
  constructor
  · intro i hi
    interval_cases i
    · check_gap weights6 1.298376 9.924406 1 3
    · check_gap weights6 1.642327 12.016094 1 4
    · check_gap weights6 2.077394 14.548632 1 4
    · check_gap weights6 2.627714 17.614932 2 4
    · check_gap weights6 3.323818 21.327493 2 4
    · check_gap weights6 4.204327 25.82252 2 5
    · check_gap weights6 5.31809 31.264929 3 5
    · check_gap weights6 6.726898 37.854391 3 5
    · check_gap weights6 8.508913 45.832662 3 5
    · check_gap weights6 10.762998 55.492451 3 6
    · check_gap weights6 13.614211 67.188157 4 6
    · check_gap weights6 17.220734 81.348874 4 6
  · norm_num
  · norm_num
  · norm_num [sum_range_succ, weights6, cost, upper]
  · norm_num [sum_range_succ, weights6, cost, upper]

def weights7 : ℕ → ℝ
  | 0 => 0.855
  | 1 => 0.813
  | 2 => 0.732
  | 3 => 0.627
  | 4 => 0.515
  | 5 => 0.408
  | 6 => 0.312
  | 7 => 0.232
  | 8 => 0.169
  | 9 => 0.12
  | 10 => 0.084
  | _ => 0.057

set_option maxHeartbeats 7000000 in
theorem table7 : Table 5.64 6.5 0.311 weights7 := by
  constructor
  · intro i hi
    interval_cases i
    · check_gap weights7 1.351114 16.7768 1 4
    · check_gap weights7 1.771386 21.221121 1 4
    · check_gap weights7 2.322388 26.842783 2 5
    · check_gap weights7 3.044781 33.953671 2 5
    · check_gap weights7 3.99188 42.948297 2 5
    · check_gap weights7 5.233581 54.325677 3 5
    · check_gap weights7 6.86152 68.717026 3 6
    · check_gap weights7 8.995841 86.920768 3 6
    · check_gap weights7 11.794056 109.946842 4 6
    · check_gap weights7 15.462673 139.072725 4 7
    · check_gap weights7 20.272439 175.914309 4 7
    · check_gap weights7 26.578314 222.515552 5 7
  · norm_num
  · norm_num
  · norm_num [sum_range_succ, weights7, cost, upper]
  · norm_num [sum_range_succ, weights7, cost, upper]

end Medium

/-- In the intermediate range of radial parameters the first block alone
gives the required lower bound, including angles beyond the small arc. -/
theorem Scale.medium_grid {m a b : ℕ} {u M z t : ℝ} (r : Scale m a b u M)
    (hu : 2 ≤ u) (hu' : u ≤ 6.5) (hz : 0 ≤ z) (hz' : z ≤ 0.85)
    (ht : z ≤ t) (ht' : t ≤ π/u) :
    (m:ℝ)*z^2*(0.36-0.1*z^2)/(1+z^2) ≤ 2*fall m a b u t := by
  rcases le_total u 2.04 with h1 | h1
  · exact Medium.combine r (by norm_num) hu h1 hz hz' ht ht' Medium.table0
  rcases le_total u 2.15 with h2 | h2
  · exact Medium.combine r (by norm_num) h1 h2 hz hz' ht ht' Medium.table1
  rcases le_total u 2.4 with h3 | h3
  · exact Medium.combine r (by norm_num) h2 h3 hz hz' ht ht' Medium.table2
  rcases le_total u 2.88 with h4 | h4
  · exact Medium.combine r (by norm_num) h3 h4 hz hz' ht ht' Medium.table3
  rcases le_total u 3.66 with h5 | h5
  · exact Medium.combine r (by norm_num) h4 h5 hz hz' ht ht' Medium.table4
  rcases le_total u 4.59 with h6 | h6
  · exact Medium.combine r (by norm_num) h5 h6 hz hz' ht ht' Medium.table5
  rcases le_total u 5.64 with h7 | h7
  · exact Medium.combine r (by norm_num) h6 h7 hz hz' ht ht' Medium.table6
  exact Medium.combine r (by norm_num) h7 hu' hz hz' ht ht' Medium.table7

end Narayana.Wing
