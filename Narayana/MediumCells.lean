module

public import Narayana.FirstBlock
public import Narayana.Attenuation
public import Narayana.Exponential

@[expose] public section

noncomputable section
namespace Narayana.Wing
open Finset Real MeasureTheory Arc
open scoped Topology

/-! Repeat every lattice point twelve times and divide the resulting list
into twelve consecutive groups of exactly m entries. The right endpoint
of each group can overshoot the target by at most one original mesh step.
This keeps the weight of each group exactly 1/12. -/

namespace Medium

def rat (x E : ℝ) := (x/(E-E⁻¹))^2

theorem rat_eq (x : ℝ) : f₂ x = rat x (Real.exp (x/2)) := by
  rw [f₂, Real.sinh_eq, Real.exp_neg, div_div_div_cancel_right₀ (by norm_num : (2:ℝ) ≠ 0)]
  rfl

theorem rat_dec {x E F : ℝ} (hx : 0 < x) (hE : 1 < E) (he : E ≤ F) :
    rat x F ≤ rat x E := by
  have hp : 0 < E := by linarith
  have hd : 0 < E-E⁻¹ := sub_pos.mpr ((inv_le_one_of_one_le₀ hE.le).trans_lt hE)
  have hb := sub_le_sub he (inv_anti₀ hp he)
  have hf := hd.trans_le hb
  exact pow_le_pow_left₀ (by positivity : 0 ≤ x/(F-F⁻¹))
    (div_le_div_of_nonneg_left hx.le hd hb) 2

theorem gap {x y d : ℝ} (X Y : ℝ)
    (hx : 0 < x) (hy : 0 < y) (hY : 1 < Y)
    (h₁ : Real.exp (x/2) ≤ X) (h₂ : Y ≤ Real.exp (y/2))
    (hd : d ≤ rat x X - rat y Y) : d ≤ f₂ x - f₂ y := by
  rw [rat_eq,rat_eq]
  exact hd.trans (sub_le_sub (rat_dec hx (Real.one_lt_exp_iff.mpr (by positivity)) h₁)
    (rat_dec hy hY h₂))

def upper (H : ℝ) (i : ℕ) := H*(((i:ℝ)+1)/12+1/108)
def lower (L : ℝ) (i : ℕ) := L*(1+(i:ℝ)/12)
def cost (H : ℝ) (i : ℕ) (d s : ℝ) := d*(1-(upper H i)^2*s/12)

structure Table (L H S : ℝ) (d : ℕ → ℝ) : Prop where
  gap : ∀ i < 12, 0 ≤ d i ∧ d i ≤ f₂ (upper H i) - f₂ (lower L i)
  pos : 0 < S
  cap : 0.85^2 ≤ S ∨ 3.142^2 ≤ S*L^2
  left : 12*0.36 ≤ ∑ i ∈ range 12, cost H i (d i) 0
  right : 12*(0.36-0.1*S) ≤ ∑ i ∈ range 12, cost H i (d i) S

variable {m a b i j k : ℕ} {L H S u M s z t : ℝ} {d : ℕ → ℝ}

theorem Table.interpolate (h : Table L H S d) (hs : 0 ≤ s) (hs' : s ≤ S) :
    12*(0.36-0.1*s) ≤ ∑ i ∈ range 12, cost H i (d i) s := by
  have he : S*(∑ i ∈ range 12, cost H i (d i) s) =
      (S-s)*(∑ i ∈ range 12, cost H i (d i) 0) +
      s*(∑ i ∈ range 12, cost H i (d i) S) := by
    rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold cost
    ring
  apply le_of_mul_le_mul_left _ h.pos
  linarith only [he,mul_le_mul_of_nonneg_left h.left (sub_nonneg.mpr hs'),
    mul_le_mul_of_nonneg_left h.right hs]

theorem chunks (F : ℕ → ℝ) (p q : ℕ) :
    ∑ k ∈ range (p*q), F k = ∑ i ∈ range p, ∑ j ∈ range q, F (i*q+j) := by
  induction p with
  | zero => simp
  | succ p ih => rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ]

theorem repeated (F : ℕ → ℝ) (m : ℕ) :
    ∑ i ∈ range 12, ∑ k ∈ range m, F ((i*m+k)/12) = 12*(∑ j ∈ range m, F j) := by
  rw [← chunks (fun x => F (x/12)),Nat.mul_comm,chunks,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have he : ∑ k ∈ range 12, F ((i*12+k)/12) = ∑ _k ∈ range 12, F i := by
    refine sum_congr rfl fun k hk => ?_
    rw [mem_range] at hk
    rw [show (i*12+k)/12 = i by omega]
  rw [he]
  simp [nsmul_eq_mul]

theorem bounds (r : Scale m a b u M) (hL : L ≤ u) (hH : u ≤ H)
    (hi : i < 12) (hk : k < m) (hj : j = (i*m+k)/12) :
    j < m ∧ grid M j ≤ upper H i ∧ lower L i ≤ numer m a b u j := by
  have hm := r.big
  have hi' := Nat.mul_le_mul_right m (show i+1 ≤ 12 from hi)
  rw [Nat.add_mul,one_mul] at hi'
  have hjm : j < m := by omega
  have ha : i*m ≤ (j+1)*12 := by omega
  have hb : 108*12*(j+1) ≤ 108*((i+1)*m)+12*m := by
    rw [Nat.add_mul,one_mul]
    omega
  have ha' : (i:ℝ)*m ≤ ((j+1:ℕ):ℝ)*12 := by exact_mod_cast ha
  have hb' : 108*12*((j+1:ℕ):ℝ) ≤ 108*(((i:ℝ)+1)*m)+12*m := by exact_mod_cast hb
  rw [r.eq] at ha' hb'
  refine ⟨hjm,?_,?_⟩
  · apply le_trans _ (show upper u i ≤ upper H i by unfold upper; gcongr)
    rw [grid,div_le_iff₀ r.Mp,upper]
    linarith only [hb']
  · apply le_trans _ (r.gridY j)
    apply le_trans (show lower L i ≤ lower u i by unfold lower; gcongr)
    rw [lower,grid,← sub_le_iff_le_add',le_div_iff₀ r.Mp]
    linarith only [ha']

theorem cell (r : Scale m a b u M) (hl : 0 < L) (hL : L ≤ u) (hH : u ≤ H)
    (hz : 0 ≤ z) (ht : z ≤ t) (ht' : t ≤ π/u) (table : Table L H S d)
    (hi : i < 12) (hk : k < m) :
    z^2/(1+z^2)*cost H i (d i) (z^2) ≤
      2*(ell t (grid M ((i*m+k)/12))-ell t (numer m a b u ((i*m+k)/12))) := by
  let j := (i*m+k)/12
  obtain ⟨hd,hf⟩ := table.gap i hi
  obtain ⟨hjm,hx,hy⟩ := bounds r hL hH hi hk (j:=j) rfl
  have hp := grid_pos r.Mp j
  have hn := r.grid_numer j
  have ht₀ := hz.trans ht
  have hπ : grid M j*t ≤ π :=
    (mul_le_mul_of_nonneg_right (r.grid_le hjm) ht₀).trans
      (by simpa [mul_comm] using (le_div_iff₀ r.up).mp ht')
  rw [show z^2/(1+z^2)*cost H i (d i) (z^2) = d i*damp z (upper H i) by
    unfold cost damp; ring]
  rcases le_total (damp z (upper H i)) 0 with hw|hw
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos hd hw)
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (pair_nonneg hp hn ht₀ hπ))
  · have h₁ := hf.trans (sub_le_sub (f₂_dec hp hx) (f₂_dec
      (by unfold lower; positivity) hy))
    exact (mul_le_mul h₁ (damp_dec hp hx z) hw (hd.trans h₁)).trans
      (pair_damp hp hn hz ht hπ)

theorem combine (r : Scale m a b u M) (hl : 0 < L) (hL : L ≤ u) (hH : u ≤ H)
    (hz : 0 ≤ z) (hz' : z ≤ 0.85) (ht : z ≤ t) (ht' : t ≤ π/u) (table : Table L H S d) :
    (m:ℝ)*z^2*(0.36-0.1*z^2)/(1+z^2) ≤ 2*fall m a b u t := by
  have hs : z^2 ≤ S := by
    rcases table.cap with h|h
    · exact (pow_le_pow_left₀ hz hz' 2).trans h
    · have hv : z*L ≤ 3.142 := (mul_le_mul_of_nonneg_left hL hz).trans
        (((le_div_iff₀ r.up).mp (ht.trans ht')).trans (by linarith [Real.pi_lt_d4]))
      have hh := (pow_le_pow_left₀ (mul_nonneg hz hl.le) hv 2).trans h
      rw [mul_pow] at hh
      exact le_of_mul_le_mul_right hh (by positivity)
  have hsum := sum_le_sum (s:=range 12) fun i hi =>
    sum_le_sum (s:=range m) fun k hk =>
      cell r hl hL hH hz ht ht' table (mem_range.mp hi) (mem_range.mp hk)
  rw [repeated (fun j => 2*(ell t (grid M j)-ell t (numer m a b u j))),
      ← mul_sum] at hsum
  simp only [sum_const, card_range, nsmul_eq_mul, ← Finset.mul_sum] at hsum
  have hh := mul_le_mul_of_nonneg_left (table.interpolate (sq_nonneg z) hs)
    (show 0 ≤ (m:ℝ)*(z^2/(1+z^2)) by positivity)
  have hf := r.strip_le t
  unfold strip at hf
  simp only [div_eq_mul_inv] at hh hsum ⊢
  linarith only [hsum,hh,hf]

end Medium

end Narayana.Wing
