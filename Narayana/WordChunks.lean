module

public import Narayana.Word

@[expose] public section

namespace Narayana.Word

theorem slab_join {m lo r s : Nat}
    (h : slab m lo r = true) (h' : slab m (lo+r) s = true) : slab m lo (r+s) = true := by
  induction s with
  | zero => exact h
  | succ s ih =>
    rw [slab,Bool.and_eq_true] at h'
    rw [← Nat.add_assoc,slab,Bool.and_eq_true,← Nat.add_assoc]
    exact ⟨h'.1,ih h'.2⟩

def series (m : Nat) : Nat → Bool
  | 0 => true
  | n+1 => slab (m+n) 1 (max 63 (m+n-1)) && series m n

theorem series_join {m r s : Nat}
    (h : series m r = true) (h' : series (m+r) s = true) : series m (r+s) = true := by
  induction s with
  | zero => exact h
  | succ s ih =>
    rw [series,Bool.and_eq_true] at h'
    rw [← Nat.add_assoc,series,Bool.and_eq_true,← Nat.add_assoc]
    exact ⟨h'.1,ih h'.2⟩

theorem series_one {m : Nat} (h : slab m 1 (max 63 (m-1)) = true) : series m 1 = true :=
  (Bool.and_eq_true _ _).mpr ⟨h,rfl⟩

end Narayana.Word
