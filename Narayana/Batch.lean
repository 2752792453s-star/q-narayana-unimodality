module

public import Narayana.Compute

@[expose] public section

namespace Narayana.Check

/-- At m we need a < m for the weak theorem, plus m ≤ a ≤ 63
for the strengthened theorem. The union gives one initial interval. -/
def limit (m : Nat) := max 63 (m-1)
def batch (lo count : Nat) : Bool :=
  every (fun j => block (lo+j) 1 (limit (lo+j))) count

end Narayana.Check
