module

@[expose] public section

/-!
An independent, kernel-only packed verifier. All arithmetic is on
arbitrary-precision natural numbers. The proof of each test is in
WordBound, WordMask and WordProof.
-/
namespace Narayana.Word

def fact : Nat → Nat
  | 0 => 1
  | j+1 => (j+1)*fact j

def mass (m a b : Nat) :=
  (fact (2*m) * fact (a+b) * fact (m+a+b)) /
    (fact m * fact a * fact b * fact (m+a) * fact (m+b))

def width (m a : Nat) := (mass m a a).log2 + 2

def rectangle (w m : Nat) : Nat → Nat
  | 0 => 1
  | j+1 =>
    let z := rectangle w m j
    ((z <<< (w*(m+j+1))) - z) / ((1 <<< (w*(j+1))) - 1)

def advance (w m a j z : Nat) :=
  let t := (z <<< (w*(a+j))) - z
  let u := (t <<< (w*(m+a+j))) - t
  (u / ((1 <<< (w*j)) - 1)) / ((1 <<< (w*(m+j))) - 1)

/-- Check all adjacent differences simultaneously with one guard bit
in each digit. The constant coefficient is checked as well. -/
def increasing (w len z : Nat) : Bool :=
  let mask := (1 <<< (w*len)) - 1
  let rep := mask / ((1 <<< w) - 1)
  let high := rep <<< (w-1)
  let diff := z + (high - rep) - ((z <<< w) &&& mask)
  diff &&& high == high

def row (w m a : Nat) : Nat → Nat → Nat → Bool
  | _, 0, _ => true
  | j, t+1, z =>
    let v := advance w m a (j+1) z
    increasing w (m*m/2+a*(j+1)+1) v && row w m a (j+1) t v

/-- The exceptional row is separately covered by core_three. -/
def one (m a : Nat) : Bool :=
  if m == 3 && a == 1 then true else
  let w := width m a
  row w m a 0 a (rectangle w m m)

def slab (m lo : Nat) : Nat → Bool
  | 0 => true
  | j+1 => one m (lo+j) && slab m lo j

end Narayana.Word
