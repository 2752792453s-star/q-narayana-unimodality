module

import Narayana.Basic
import Narayana.Batch
import Narayana.WordChunks

public section

/-!
A separate count of the finite triangles. Each m has 1 ≤ a ≤ max 63 (m-1),
1 ≤ b ≤ a and floor((m² + 2ab)/2) adjacent left-side comparisons.
The larger computation also has one array entry at degree 0 per triple.
These counts do not serve as assumptions of any polynomial theorem.
-/

namespace Narayana.Coverage

set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

/-- The limit is literally the one used in each kernel row. -/
theorem series_step (n : ℕ) :
    Word.series 1 (n+1) =
      (Word.slab (1+n) 1 (Check.limit (1+n)) && Word.series 1 n) := rfl

theorem comparison_length (m a b : ℕ) : m*m/2+a*b = D m a b/2 := by
  unfold D
  rw [Nat.mul_assoc 2]
  omega

/-- A sum over 1,...,n. -/
def upto : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n+1, f => upto n f + f (n+1)

theorem upto_eq (n : ℕ) (f : ℕ → ℕ) :
    upto n f = ∑ i ∈ Finset.range n, f (i+1) := by
  induction n with
  | zero => simp [upto]
  | succ n ih => rw [upto, ih, Finset.sum_range_succ]

def pairs (n : ℕ) := upto n Check.limit
def triples (n : ℕ) := upto n fun m => upto (Check.limit m) fun a => a
def steps (n : ℕ) := upto n fun m =>
  upto (Check.limit m) fun a => upto a fun b => D m a b / 2

theorem triangle (r : ℕ) : 2 * upto r (fun a => a) = r*(r+1) := by
  induction r with
  | zero => simp [upto]
  | succ r ih =>
    rw [upto, mul_add, ih]
    ring

theorem line (m a r : ℕ) : 2 * upto r (fun b => D m a b / 2) =
    2*r*(m*m/2) + a*r*(r+1) := by
  induction r with
  | zero => simp [upto]
  | succ r ih =>
    have he : D m a (r+1) / 2 = m*m/2+a*(r+1) := by
      unfold D
      rw [Nat.mul_assoc 2]
      omega
    rw [upto, mul_add, ih, he]
    ring

theorem face (m r : ℕ) :
    24 * upto r (fun a => upto a fun b => D m a b / 2) =
    12*r*(r+1)*(m*m/2) + r*(r+1)*(3*r^2+7*r+2) := by
  induction r with
  | zero => simp [upto]
  | succ r ih =>
    rw [upto, mul_add, ih,
      show 24 * upto (r+1) (fun b => D m (r+1) b / 2) =
        12 * (2 * upto (r+1) (fun b => D m (r+1) b / 2)) by ring, line]
    ring

theorem triples_formula (n : ℕ) : triples n =
    upto n (fun m => let r := Check.limit m; r*(r+1)/2) := by
  unfold triples
  apply congrArg (upto n)
  funext m
  dsimp only
  have := triangle (Check.limit m)
  omega

theorem steps_formula (n : ℕ) : steps n =
    upto n (fun m => let r := Check.limit m
                     (12*r*(r+1)*(m*m/2) + r*(r+1)*(3*r^2+7*r+2)) / 24) := by
  unfold steps
  apply congrArg (upto n)
  funext m
  dsimp only
  have := face m (Check.limit m)
  omega

theorem new_total : pairs 107 = 7687 ∧ triples 107 = 289500 ∧
    steps 107 = 1206078026 ∧ steps 107 + triples 107 = 1206367526 := by
  rw [triples_formula, steps_formula]
  decide +kernel

theorem old_total : triples 239 = 2360624 ∧ steps 239 = 58964669928 ∧
    steps 239 + triples 239 = 58967030552 := by
  rw [triples_formula, steps_formula]
  decide +kernel

end Narayana.Coverage

#check Narayana.Coverage.new_total
#check Narayana.Coverage.old_total
#print axioms Narayana.Coverage.new_total
#print axioms Narayana.Coverage.old_total
