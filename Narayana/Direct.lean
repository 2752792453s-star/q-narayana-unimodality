module

public import Narayana.Join
public import Narayana.MiddleCircle
public import Narayana.MediumGrid
public import Narayana.DeepCircle
public import Narayana.CloseCase
public import Narayana.WordReduction

@[expose] public section

/-!
Unconditional analysis of the whole left half. This route bypasses
the external super Catalan theorem by extending the range of the
integration argument. The two finite computations are made
with kernel reduction and natural numbers of arbitrary size.
-/

noncomputable section
namespace Narayana
open Arc Wing

theorem positive_circle {m a b k : ℕ} {u M : ℝ}
    (r : Scale m a b u M) (he : radial m a b u = u*offset m (D m a b) k) :
    0 < delta (P m a b) k := by
  have hc := r.path_cont he
  apply r.extract he
  rcases le_total u 2 with h|h
  · exact (show Close m a b u M from ⟨r,h⟩).finish hc
  rcases le_total u 6.5 with h'|h'
  · have hm : Intermediate m a b u M :=
      ⟨r,h,h',fun {_ _} => r.medium_grid h h'⟩
    exact hm.finish hc
  exact r.deep_finish h' hc

theorem large_core {m : ℕ} (hm : 108 ≤ m) :
    StrictCore m := by
  intro a b hb hba ha k hk
  refine ⟨by unfold Exceptional; omega,fun _ => ?_⟩
  have h : Base m a b := ⟨hm,hb,hba,ha⟩
  rcases h.split hk with hp | ⟨u,M,r,he⟩
  · exact hp
  exact positive_circle r he

theorem large_strict {m : ℕ} (hm : 108 ≤ m) : StrictAt m := by
  have he := large_core hm
  exact strict_expand (by omega) (fun a b hb hba ha => he a b hb hba (by omega)) he

theorem large_row {n m k : ℕ} (hm : m ≤ n) (hk : k ≤ n-m) (ht : 108 ≤ m) :
    Row n m k :=
  original_result hm hk (strict_seed (large_core ht))

theorem strict_of_series (hc : Word.series 1 107 = true) :
    ∀ m, 1 ≤ m → StrictAt m := by
  intro m hm
  rcases lt_or_ge m 108 with ht|ht
  · exact Word.strict_ok hc hm (by omega)
  exact large_strict ht

theorem conjecture_of_strict (h : ∀ m, 1 ≤ m → StrictAt m) : Conjecture1 := by
  intro n m k hm hk
  apply original_result hm hk
  by_cases e : m = 0
  · exact small_m _ (by omega)
  exact strict_seed (fun a b hb hba _ => h m (by omega) a b (by omega) hb)

end Narayana
