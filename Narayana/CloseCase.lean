module

public import Narayana.SmallBands
public import Narayana.CloseLast

@[expose] public section

noncomputable section
namespace Narayana.Wing
open Finset Real MeasureTheory Arc
open scoped Topology

/-! First of the three radial regimes. -/
variable {m a b : ℕ} {u M t : ℝ}

theorem Close.finish (h : Close m a b u M) (hf : Continuous (pathValue m a b u M)) :
    0 < ∫ t in (0:ℝ)..π*M, (pathValue m a b u M t).re := by
  apply area_pos (W:=totalY m a b u)
  rw [← area_add hf _ 0 (π/u),← area_add hf _ 0 0.6]
  linarith [h.positive hf,h.middle hf,h.last hf]

end Narayana.Wing
