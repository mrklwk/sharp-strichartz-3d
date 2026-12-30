module

public import Strichartz.SignPlaneKernel
import all Strichartz.SignPlaneKernel
public import Strichartz.SignPlaneDigits
import all Strichartz.SignPlaneDigits

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Transfer the finite integer tests to weighted inequalities for each row. -/
noncomputable section
open Finset Real
namespace Strichartz.Projection.Schur

theorem every_true {f : ℕ → Bool} {n : ℕ} (h : every f n = true) :
    ∀ k ≤ n, f k = true := by
  induction n with
  | zero => simpa [every] using h
  | succ n ih =>
    rw [every,Bool.and_eq_true] at h
    intro k hk
    rcases hk.eq_or_lt with he|he
    · exact he.symm ▸ h.2
    · exact ih h.1 k (by omega)

private theorem low_ok (n : ℕ) (hn : n ≤ 16) : checkN n = true := by
  interval_cases n
  · exact block0
  · exact block1
  · exact block2
  · exact block3
  · exact block4
  · exact block5
  · exact block6
  · exact block7
  · exact block8
  · exact block9
  · exact block10
  · exact block11
  · exact block12
  · exact block13
  · exact block14
  · exact block15
  · exact block16

theorem low_test {n l i : ℕ} (hl : 0 < n+l) (hu : n+l ≤ 16) (hi : i ≤ n) :
    test n l i := by
  have h := low_ok n (by omega)
  unfold checkN at h
  have hc := every_true h l (by omega)
  simp only [check,beq_iff_eq,Bool.or_eq_true] at hc
  exact of_decide_eq_true (every_true (hc.resolve_left hl.ne') i hi)

theorem subtotal_eq (f : ℕ → ℕ) (n : ℕ) :
    subtotal f n = ∑ i ∈ range (n+1), f i := by
  induction n with
  | zero => simp [subtotal]
  | succ n ih => rw [subtotal,ih,sum_range_succ _ (n+1)]

theorem pick_eq {n k : ℕ} (h : k ≤ n) : pick n k = n.choose k :=
  (Nat.choose_eq_factorial_div_factorial h).symm

theorem atom_scale (p r i k : ℕ) (h : k ≤ i) (ha : 0 < p+r) :
    atom ((p:ℝ)/(p+r:ℝ)) i k * (p+r:ℝ)^i =
      i.choose k * (p:ℝ)^(i-k) * r^k := by
  have hh : 0 < (p+r:ℝ) := by exact_mod_cast ha
  have he : (1-(p:ℝ)/(p+r:ℝ)) = r/(p+r:ℝ) := by field_simp;ring
  unfold atom
  rw [he,show (p+r:ℝ)^i = (p+r:ℝ)^(i-k)*(p+r:ℝ)^k by rw [← pow_add,Nat.sub_add_cancel h],
    div_pow,div_pow]
  field_simp

theorem entry_scale (p r i j l : ℕ) (ha : 0 < p+r) :
    entry ((p:ℝ)/(p+r:ℝ)) l i j * (p+r:ℝ)^(i+j+l) = (num i j l p r : ℝ) := by
  rw [entry_short,Nat.add_assoc i j l,pow_add (p+r:ℝ) i (j+l),sum_mul,num,subtotal_eq,Nat.cast_sum]
  refine sum_congr rfl fun t ht => ?_
  rw [mem_range] at ht
  rw [mul_mul_mul_comm,atom_scale p r i t (by omega) ha,
    atom_scale p r (j+l) (t+l) (by omega) ha,
    pick_eq (show t ≤ i by omega),pick_eq (show t+l ≤ j+l by omega),
    show i+j-2*t=i-t+(j-t) by omega,Nat.add_sub_add_right,
    show 2*t+l=t+(t+l) by omega]
  push_cast
  rw [pow_add (p:ℝ),pow_add (r:ℝ)]
  ring

theorem q_scale (i j l : ℕ) :
    entry q l i j * 307^(i+j+l) = (num i j l 107 200 : ℝ) := by
  have h := entry_scale 107 200 i j l (by decide)
  norm_num [q] at h ⊢
  exact h

theorem y_scale (i l : ℕ) :
    entry y l i i * 193^(2*i+l) = (num i i l 93 100 : ℝ) := by
  have h := entry_scale 93 100 i i l (by decide)
  norm_num [y,two_mul] at h ⊢
  exact h

theorem row_scale (n l i : ℕ) :
    (∑ j ∈ range (n+1), entry q l i j * (x n l j : ℝ)) * 307^(i+n+l) = (numRow n l i : ℝ) := by
  rw [numRow,subtotal_eq,Nat.cast_sum,sum_mul]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  push_cast
  rw [← q_scale,show (307:ℝ)^(i+n+l) = 307^(i+j+l)*307^(n-j) by rw [← pow_add,show i+j+l+(n-j)=i+n+l by omega]]
  ring

def delta (i l : ℕ) := (dy i l : ℝ)/100000
def charge (i l : ℕ) := (twice i l : ℝ) * (delta i l - s * entry y l i i)

def Witness (n l : ℕ) (v : ℕ → ℝ) :=
  ∀ i ≤ n, 0 < v i ∧
    m * b (n-i) * (∑ j ∈ range (n+1), entry q l i j * v j) ≤ charge i l * v i

set_option maxHeartbeats 800000 in
theorem small {n l : ℕ} (hl : 0 < n+l) (hu : n+l ≤ 16) :
    Witness n l (fun j => ↑(x n l j)) := by
  intro i hi
  have ht := low_test hl hu hi
  unfold test at ht
  dsimp only at ht
  have hc := ht.2
  rw [pick_eq (show n-i ≤ 2*(n-i) by omega)] at hc
  have hb := (Nat.cast_le (α := ℝ)).mpr hc
  push_cast at hb
  rw [← row_scale,← y_scale] at hb
  refine ⟨by exact Nat.cast_pos.mpr ht.1,?_⟩
  apply le_of_mul_le_mul_left _ (show 0 < (100000:ℝ)*4^(n-i)*307^(i+n+l)*193^(2*i+l) by positivity)
  unfold m b charge delta s
  rw [show (100000:ℝ)*4^(n-i)*307^(i+n+l)*193^(2*i+l) *
        (71057/100000 * (↑((2*(n-i)).choose (n-i))/4^(n-i)) *
          (∑ j ∈ range (n+1), entry q l i j * (x n l j : ℝ))) =
      71057 * ↑((2*(n-i)).choose (n-i)) *
        ((∑ j ∈ range (n+1), entry q l i j * (x n l j : ℝ))*307^(i+n+l))*193^(2*i+l)
       by field_simp]
  linarith only [hb]

end Strichartz.Projection.Schur
