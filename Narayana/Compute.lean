module

@[expose] public section

/-!
Executable checker, using only Lean's exact Int and Nat. No FFI. All
structural recursions are bounded. Correctness is proved in ArrayProof
and Checking. Parameters are m, a, b and the coefficient index i.
-/
namespace Narayana.Check

abbrev Buffer := Array Int

@[inline] def read (s : Buffer) (i : Nat) : Int :=
  if h : i < s.size then s[i] else 0

@[inline] def lag (f : Nat → Int) (r i : Nat) : Int :=
  if r ≤ i then f (i-r) else 0

@[inline] def reflected (s : Buffer) (D i : Nat) : Int :=
  if h : i < s.size then s[i] else if i ≤ D+1 then -read s (D+1-i) else 0

/-- Solve (1-X^y)Q = (1-X^x)F in increasing degree order. -/
@[specialize] def fill (f : Nat → Int) (x y : Nat) : Nat → Buffer → Buffer
  | 0, s => s
  | n+1, s =>
    let i := s.size
    let v := (f i - lag f x i) + lag (read s) y i
    fill f x y n (s.push v)

@[inline] def pass (n x y : Nat) (f : Nat → Int) :=
  fill f x y n (Array.mkEmpty n)

def base (m : Nat) : Nat → Buffer
  | 0 => #[1,-1]
  | t+1 => pass (m*m/2+1) (m+t+1) (t+1) (read (base m t))

def advance (m a b : Nat) (old : Buffer) : Buffer :=
  let dd := m*m + 2*a*b
  let len := dd/2+a+1
  let tmp := pass len (a+b+1) (b+1) (reflected old dd)
  pass len (m+a+b+1) (m+b+1) (read tmp)

@[inline] def valid (m a b i : Nat) (v : Int) : Bool :=
  if m == 3 && a == 1 && b == 1 && i == 5 then v == 0 else decide (0 < v)

@[specialize] def every (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => f n && every f n

def row (m a : Nat) : Nat → Nat → Buffer → Bool
  | _, 0, _ => true
  | b, left+1, old =>
    let v := advance m a b old
    every (fun i => valid m a (b+1) i (read v i)) v.size && row m a (b+1) left v

/-- For one m, check all a in [low, low+count) and all b in [1,a]. -/
def block (m low count : Nat) : Bool :=
  let start := base m m
  every (fun j => row m (low+j) 0 (low+j) start) count

def core (m : Nat) := block m 1 (m-1)
def extra (m : Nat) := block m m (64-m)

end Narayana.Check
