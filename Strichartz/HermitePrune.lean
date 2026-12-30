module

public import Strichartz.HermiteEntry
import all Strichartz.HermiteEntry

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Pruning the finite tests. Once the total degree reaches twice a
row's cutoff, the diagonal margin is uniformly positive. The endpoint
test therefore removes every block with small binomial coefficient.
Only a scalar comparison is needed for the other large blocks. -/
noncomputable section
namespace Strichartz.Free.Stability.Hermite
open Finset
open scoped Classical

theorem p_lt {n : ℕ} (hn : 3 ≤ n) (j : ℕ) : p n j < 1 := by
  have h1 (n : ℕ) (hn : 3 ≤ n) (j : ℕ) : 2*(n.choose j : ℝ) < 2^n := by
    induction n, hn using Nat.le_induction generalizing j with
    | base =>
      by_cases hj : j ≤ 3
      · interval_cases j <;> norm_num [Nat.choose]
      rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge hj)]
      norm_num
    | succ n hn ih =>
      rw [pow_succ]
      rcases j with _|j
      · have h := ih 0
        simp only [Nat.choose_zero_right,Nat.cast_one] at h ⊢
        linarith
      rw [Nat.choose_succ_succ,Nat.cast_add]
      linarith only [ih j,ih (j+1)]
  exact (div_lt_iff₀ (by positivity : (0:ℝ) < 2^n)).mpr (by simpa using h1 n hn j)

theorem positive_bound (j : ℕ) (hj : j < 11) : 0 < ((row j).bound:ℝ) := by
  interval_cases j <;>
    norm_num [row,row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10]

namespace Row
variable (r : Row) (hr : r.check = true)
include hr

theorem constant_from {i : Index} (hi : r.cutoff ≤ i.1+i.2) : r.read i = (r.c,r.diag) := by
  have hc := (r.ok hr).2.2.2.2.1
  simp only [read,if_neg (show ¬i.1+i.2 < 8 by omega),if_neg (not_lt.mpr hi)]

theorem margin (i j : Index) (hn : 2*r.cutoff ≤ i.1+i.2+(j.1+j.2)) :
    (r.bound:ℝ)/27 ≤ r.interior i j := by
  have he (i j : Index) (hj : r.cutoff ≤ j.1+j.2) :
      (r.bound:ℝ)/27 ≤ r.interior i j := by
    have ht := r.interior_bound hr i (208,0) (by dsimp; omega)
    have h := (r.constant_from hr hj).trans (r.tail_read hr
      (i:=(208,0)) (by decide)).symm
    simpa only [interior,x,Row.h,h] using ht
  by_cases hj : r.cutoff ≤ j.1+j.2
  · exact he i j hj
  have hh := he j i (by omega)
  unfold interior at hh ⊢
  rw [add_comm (r.x i)]
  linarith only [hh]

theorem edge_margin (i : Index) (hi : r.cutoff ≤ i.1+i.2) :
    1 + (r.bound:ℝ)/27 ≤ (1+(r.bound:ℝ)) * (1-r.z i) := by
  obtain ⟨hb,_,_,hl,_,_,_,hd⟩ := r.ok hr
  have hb' : 0 ≤ (r.bound:ℝ) := by exact_mod_cast hb
  have hl' : 0 ≤ (r.l:ℝ) := by exact_mod_cast hl
  have hd' : (1+(r.bound:ℝ)/27) * (1+(r.l:ℝ)/2)^2 ≤
      (1+(r.bound:ℝ)) * ((1+(r.l:ℝ)/2)^2 - (r.c:ℝ)/10^6 - ((r.l:ℝ)/2)^2) := by
    simpa only [Rat.cast_div,Rat.cast_mul,Rat.cast_add,Rat.cast_sub,Rat.cast_pow,
      Rat.cast_ofNat,Rat.cast_one,Rat.cast_natCast] using (Rat.cast_le (K := ℝ)).mpr hd
  rw [z,x,r.constant_from hr hi,one_sub_div (by positivity),← mul_div_assoc,
    le_div_iff₀ (by positivity)]
  linarith only [hd',mul_nonneg (show 0 ≤ 1+(r.bound:ℝ) by positivity)
    (mul_nonneg (sq_nonneg ((r.l:ℝ)/2)) (p_nn (i.1+i.2) i.2))]

theorem thin (a b : ℕ) (hn : 2*r.cutoff ≤ a+b) (hp : p (a+b) b ≤ 1/27)
    (v : Index → ℂ) :
    projected a b v ≤ ∑ i ∈ box a b, r.diagWeight a b i * ‖v i‖^2 := by
  have hc := r.bound_nn hr
  apply weighted_complex a b hc (q:=(r.bound:ℝ)/27) (by positivity)
    ((mul_le_mul_of_nonneg_left hp hc).trans_eq (by ring))
  intro i hi
  right
  by_cases he : endRow a b i
  · rw [diagWeight,if_pos he]
    have h := r.edge_margin hr (a,b) (by dsimp; omega)
    have hw : 0 ≤ 1-r.z (a,b) :=
      nonneg_of_mul_nonneg_right ((show 0 ≤ 1+(r.bound:ℝ)/27 by positivity).trans h)
        (by positivity)
    exact h.trans (mul_le_mul_of_nonneg_right (cost_edge a b hc he) hw)
  rw [diagWeight,if_neg he]
  simp only [box,mem_product,mem_range] at hi
  have h := r.margin hr i (other a b i) (by simp only [other]; omega)
  exact (add_le_add_right h 1).trans (le_mul_of_one_le_left
    (by linarith [show 0 ≤ (r.bound:ℝ)/27 by positivity]) (cost_pos a b hc i))

end Row
end Strichartz.Free.Stability.Hermite
