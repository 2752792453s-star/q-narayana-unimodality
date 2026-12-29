module

import Narayana.Statement
import Narayana.Plateau
import Narayana.Reflect

public section

/-!
A smaller inspection target. This checks all infinite parts and
identifies the exact remaining finite statement without importing
the 107 large row evaluations. For the full result, use Narayana.lean.
-/

open Narayana

example (n m k : ℕ) (hm : m ≤ n) (hk : k ≤ n - m) (h : 108 ≤ m) :
    Row n m k := large_row hm hk h
example (m : ℕ) (hm : 108 ≤ m) : StrictAt m := large_strict hm
example : Word.series 1 107 = true → Conjecture1 ∧ StrictStatement := complete_reduction
example : Check.batch 1 239 = true → QinRange 240 → Conjecture1 := from_checked_and_Qin

#print Narayana.Original
#print Narayana.Row
#check Narayana.four_sevens
#check Narayana.large_row
#check Narayana.large_strict
#check Narayana.complete_reduction
#check Narayana.from_checked_and_Qin
#check Narayana.strict_from_checked_and_Qin

#print axioms Narayana.four_sevens
#print axioms Narayana.G_strong
#print axioms Narayana.middle240
#print axioms Narayana.large_row
#print axioms Narayana.large_strict
#print axioms Narayana.complete_reduction
#print axioms Narayana.from_checked_and_Qin
#print axioms Narayana.strict_from_checked_and_Qin
