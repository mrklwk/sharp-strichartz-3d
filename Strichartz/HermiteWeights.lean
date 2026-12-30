module

public import Strichartz.HermiteCheck
import all Strichartz.HermiteCheck

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Uniform bounds for all indices of each rational row. -/
noncomputable section
namespace Strichartz.Free.Stability.Hermite.Row

variable (r : Row)

def x (i : Index) : ℝ := ((r.read i).1:ℝ)/10^6
def h (i : Index) : ℝ := ((r.read i).2:ℝ)/10^21

def z (i : Index) := (r.x i + ((r.l:ℝ)/2)^2*(1-p (i.1+i.2) i.2))/(1+(r.l:ℝ)/2)^2

def interior (i j : Index) : ℝ :=
  envelope r.l r.lo r.hi (r.x i + r.x j) - r.h i - r.h j + (r.diag:ℝ)/10^21

variable (hr : r.check = true)
include hr

theorem ok : 0 ≤ r.bound ∧ 0 ≤ r.lo ∧ 0 ≤ r.hi ∧ 0 ≤ r.l ∧
    8 ≤ r.cutoff ∧ r.cutoff ≤ 104 ∧ r.floor ≤ r.c ∧
    (1+r.bound/27) * (1+r.l/2)^2 ≤
      (1+r.bound) * ((1+r.l/2)^2 - (r.c:ℚ)/10^6 - (r.l/2)^2) := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hr
  exact hr.1.1

theorem read_test (i : Index) : r.test (r.read i) = true := by
  obtain ⟨_,hl,hh,_,_,_,hc,_⟩ := r.ok hr
  simp only [check,Bool.and_eq_true,List.all_eq_true] at hr
  have hu (m : ℕ) (hm : r.floor ≤ m) : r.test (m,r.diag) = true := by
    have ht := hr.1.2
    simp only [test,decide_eq_true_eq] at ht ⊢
    have hs : (r.floor:ℚ)/10^6 + (r.c:ℚ)/10^6 ≤ m/10^6 + (r.c:ℚ)/10^6 := by
      gcongr
    exact ⟨ht.1.trans hm,ht.2.1.trans (sub_le_sub (mul_le_mul_of_nonneg_left hs hl) le_rfl),
      ht.2.2.trans (sub_le_sub (mul_le_mul_of_nonneg_left hs hh) le_rfl)⟩
  unfold read
  dsimp only
  split
  · generalize hh : r.low[(_ : ℕ)]? = opt
    cases opt with
    | none => exact hr.1.2
    | some e => exact hr.2 _ (List.mem_of_getElem? ‹_›)
  split
  · exact hu _ (Nat.le_add_right _ _)
  · exact hu _ hc

theorem read_bound (i : Index) :
    (if 33/17 ≤ r.lo then 220000 else 190000) ≤ (r.read i).1 ∧
    (r.bound:ℝ)/27 + r.h i ≤ envelope r.l r.lo r.hi (r.x i + (r.c:ℝ)/10^6) := by
  have ht := r.read_test hr i
  simp only [test,decide_eq_true_eq,line] at ht
  refine ⟨ht.1,le_min ?_ ?_⟩
  · unfold h weight intercept x
    simpa only [Rat.cast_div,Rat.cast_mul,Rat.cast_add,Rat.cast_sub,Rat.cast_pow,Rat.cast_ofNat,Rat.cast_one,Rat.cast_intCast,Rat.cast_natCast] using (Rat.cast_le (K := ℝ)).mpr ht.2.1
  · unfold h weight intercept x
    simpa only [Rat.cast_div,Rat.cast_mul,Rat.cast_add,Rat.cast_sub,Rat.cast_pow,Rat.cast_ofNat,Rat.cast_one,Rat.cast_intCast,Rat.cast_natCast] using (Rat.cast_le (K := ℝ)).mpr ht.2.2

omit hr in
theorem x_pos (i : Index) : 0 ≤ r.x i := by
  unfold x
  positivity

theorem x_last (hl : 33/17 ≤ r.lo) (i : Index) : 11/50 ≤ r.x i := by
  have h₁ := (r.read_bound hr i).1
  rw [if_pos hl] at h₁
  unfold x
  linarith only [show (220000:ℝ) ≤ (r.read i).1 by exact_mod_cast h₁]

theorem bound_nn : 0 ≤ (r.bound:ℝ) := by exact_mod_cast (r.ok hr).1

theorem tail_read {i : Index} (hi : 104 ≤ i.1 + i.2) : r.read i = (r.c,r.diag) := by
  have hc := (r.ok hr).2.2.2.2.2.1
  simp only [read,if_neg (show ¬i.1+i.2 < 8 by omega),if_neg (show ¬i.1+i.2 < r.cutoff by omega)]

theorem interior_bound (i j : Index) (hn : 208 ≤ i.1+i.2+(j.1+j.2)) :
    (r.bound:ℝ)/27 ≤ r.interior i j := by
  have he (i j : Index) (hj : 104 ≤ j.1+j.2) : (r.bound:ℝ)/27 ≤ r.interior i j := by
    have ht := (r.read_bound hr i).2
    have hx : r.x j = (r.c:ℝ)/10^6 := by rw [x,tail_read r hr hj]
    have hh : r.h j = (r.diag:ℝ)/10^21 := by rw [h,tail_read r hr hj]
    rw [interior,hx,hh]
    linarith only [ht]
  by_cases hj : 104 ≤ j.1+j.2
  · exact he i j hj
  have hh := he j i (by omega)
  unfold interior at hh ⊢
  rw [add_comm (r.x i)]
  linarith only [hh]

theorem end_bound (i : Index) (hi : 104 ≤ i.1+i.2) :
    1 + (r.bound:ℝ)/27 ≤ (1+(r.bound:ℝ)) * (1-r.z i) := by
  obtain ⟨hb,_,_,hl,_,_,_,hd⟩ := r.ok hr
  have hb' : 0 ≤ (r.bound:ℝ) := by exact_mod_cast hb
  have hl' : 0 ≤ (r.l:ℝ) := by exact_mod_cast hl
  have hd' : (1+(r.bound:ℝ)/27) * (1+(r.l:ℝ)/2)^2 ≤
      (1+(r.bound:ℝ)) * ((1+(r.l:ℝ)/2)^2 - (r.c:ℝ)/10^6 - ((r.l:ℝ)/2)^2) := by
    simpa only [Rat.cast_div,Rat.cast_mul,Rat.cast_add,Rat.cast_sub,Rat.cast_pow,Rat.cast_ofNat,Rat.cast_one,Rat.cast_natCast] using (Rat.cast_le (K := ℝ)).mpr hd
  rw [z,x,tail_read r hr hi,one_sub_div (by positivity),← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [hd',mul_nonneg (show 0 ≤ 1+(r.bound:ℝ) by positivity)
    (mul_nonneg (sq_nonneg ((r.l:ℝ)/2)) (p_nn (i.1+i.2) i.2))]

end Strichartz.Free.Stability.Hermite.Row
