module

public import Narayana.Compute

@[expose] public section

/-! Pure Lean correctness of the increasing-order division loop. -/
namespace Narayana.Check

def cut (y : Nat) (u : Nat → Int) (i : Nat) := u i - lag u y i
def EqTo (n : Nat) (u v : Nat → Int) : Prop := ∀ i, i < n → u i = v i

variable {x y n : Nat} {u v z : Nat → Int}

theorem EqTo.symm (e : EqTo n u v) : EqTo n v u := fun i h => (e i h).symm

theorem EqTo.trans (e : EqTo n u v) (f : EqTo n v z) : EqTo n u z :=
  fun i h => (e i h).trans (f i h)

theorem EqTo.cut_eq (e : EqTo n u v) (x : Nat) : EqTo n (cut x u) (cut x v) := by
  intro i hi
  unfold cut lag
  rw [e _ hi,e (i-x) (by omega)]

theorem EqTo.cancel {u v : Nat → Int} (hy : 0 < y)
    (e : EqTo n (cut y u) (cut y v)) : EqTo n u v := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    have t := e _ hi
    unfold cut lag at t
    split at t
    · rw [ih (i-y) (by omega) (by omega)] at t; omega
    · omega

theorem cut_comm (x y : Nat) (u : Nat → Int) : cut x (cut y u) = cut y (cut x u) := by
  funext i
  simp only [cut,lag,Nat.sub_sub,Nat.add_comm x y]
  by_cases hx : x ≤ i <;> by_cases hy : y ≤ i <;> by_cases hs : x+y ≤ i <;>
    simp only [ite_eq_left, *, show (y ≤ i-x) ↔ (x+y ≤ i ∨ (i<x ∧ y=0)) by omega,
      show (x ≤ i-y) ↔ (x+y ≤ i ∨ (i<y ∧ x=0)) by omega] <;> grind

theorem push_read (s : Buffer) (z : Int) {i : Nat} (hi : i < s.size) :
    read (s.push z) i = read s i := by
  rw [read, dite_eq_left (by simp;omega),Array.getElem_push_lt hi,read,dite_eq_left hi]

theorem push_at (s : Buffer) (z : Int) : read (s.push z) s.size = z := by
  rw [read,dite_eq_left (by simp),Array.getElem_push_eq]

theorem fill_size (u : Nat → Int) (x y n : Nat) (s : Buffer) :
    (fill u x y n s).size = s.size + n := by
  induction n generalizing s with
  | zero => simp [fill]
  | succ n ih => rw [fill,ih,Array.size_push]; omega

theorem fill_correct (u : Nat → Int) (x n : Nat) (hy : 0 < y) (s : Buffer)
    (hs : EqTo s.size (cut y (read s)) (cut x u)) :
    EqTo (s.size+n) (cut y (read (fill u x y n s))) (cut x u) := by
  induction n generalizing s with
  | zero => simpa [fill]
  | succ n ih =>
    let val := (u s.size - lag u x s.size) + lag (read s) y s.size
    let t := s.push val
    have et : t.size = s.size + 1 := Array.size_push ..
    have hprev : EqTo s.size (read t) (read s) := fun _ hi => push_read s val hi
    have step : EqTo t.size (cut y (read t)) (cut x u) := by
      intro i hi
      by_cases he : i < s.size
      · exact ((hprev.cut_eq y).trans hs) i he
      have ei : i = s.size := by omega
      subst i
      have hl : lag (read t) y s.size = lag (read s) y s.size := by
        unfold lag
        split
        · exact hprev _ (by omega)
        · rfl
      unfold cut
      rw [hl,show read t s.size = val from push_at ..]
      exact Int.add_sub_cancel ..
    have ok := ih t step
    rw [show t.size + n = s.size+(n+1) by omega] at ok
    exact ok

@[simp] theorem pass_size (n x y : Nat) (u : Nat → Int) : (pass n x y u).size = n := by
  simp [pass,fill_size]

theorem pass_correct (u : Nat → Int) (n x : Nat) (hy : 0 < y) :
    EqTo n (cut y (read (pass n x y u))) (cut x u) := by
  simpa only [pass, Array.mkEmpty_eq, Array.size_empty, Nat.zero_add] using
    fill_correct u x n hy (Array.mkEmpty n) (by simp [EqTo])

theorem double_pass (u : Nat → Int) (n x z : Nat) {y w : Nat} (hy : 0 < y) (hw : 0 < w) :
    EqTo n (cut y (cut w (read (pass n z w (read (pass n x y u)))))) (cut x (cut z u)) := by
  have h₁ := (pass_correct (read (pass n x y u)) n z hw).cut_eq y
  rw [cut_comm y z] at h₁
  rw [cut_comm x z]
  exact h₁.trans ((pass_correct u n x hy).cut_eq z)

theorem every_iff (f : Nat → Bool) (n : Nat) :
    every f n = true ↔ ∀ i, i < n → f i = true := by
  induction n with
  | zero => simp [every]
  | succ n ih =>
    rw [every, Bool.and_eq_true,ih]
    exact ⟨fun ⟨h,hh⟩ i hi => if hi' : i=n then hi' ▸ h else hh i (by omega),
      fun h => ⟨h n (by omega),fun i hi => h i (by omega)⟩⟩

end Narayana.Check
