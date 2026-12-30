module

public import Strichartz.ZonalGlobal
import all Strichartz.ZonalGlobal
public import Strichartz.ZonalBins
import all Strichartz.ZonalBins
public import Strichartz.ZonalList
import all Strichartz.ZonalList
public import Strichartz.ZonalConvolution
import all Strichartz.ZonalConvolution

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The grouped estimate for every tail, including the infinite range
of output degrees that belongs to column 99. -/
noncomputable section
open Finset Real
namespace Strichartz.Free.Gauss.Zonal
open PolynomialTest Tensor

def pairSum (p : ℕ → ℝ) (d : ℕ) :=
  ∑ a ∈ Icc 2 46, ∑ b ∈ Icc 2 46 with capped (a+b) = d,
    Cost.val p (bag a) * Cost.val p (bag b)

def rows (N d : ℕ) := (range (N+1)).filter fun i => capped i = d

variable (S : Finset R3) (z : R3 → ℂ) (N : ℕ)
variable (hr : Cancel S (fun x => (z x).re)) (hi : Cancel S (fun x => (z x).im))
  (hm : 0 < PolynomialTest.mass S z N)

include hr hi hm in
theorem grouped_conv (d : ℕ) :
    ∑ i ∈ rows N d, convolution S z i ≤
      (PolynomialTest.mass S z N)^2 * pairSum (shares S z N) d := by
  refine (conv_bound N d (degreeMass S z) (degreeMass_nonneg _ _)
    (mass_cancel S z hr hi)).trans_eq ?_
  simp only [pairSum,mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [← mul_sum]
  change (∑ i ∈ rows N a, degreeMass S z i) * (∑ i ∈ rows N b, degreeMass S z i) = _
  unfold rows
  rw [bins S z N hr hi hm,bins S z N hr hi hm]
  ring

include hr hi hm in
theorem grouped_tail (d : ℕ) (hd : 28 ≤ d) :
    |∑ i ∈ rows N d, rowValue S z i| ≤
    √(PolynomialTest.mass S z N) * PolynomialTest.mass S z N *
      √(47/50 * (pairSum (shares S z N) d * Cost.val (shares S z N) (bag d))) := by
  have hi' : ∀ i ∈ rows N d, 28 ≤ i := by
    intro i h
    have he := (mem_filter.mp h).2
    unfold capped at he
    omega
  have h := grouped_row S z _ hi'
  have hp : 0 ≤ pairSum (shares S z N) d := by
    exact sum_nonneg fun a _ => sum_nonneg fun b _ =>
      mul_nonneg (bins_nn S z N hm a) (bins_nn S z N hm b)
  have hq := bins_nn S z N hm d
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs,mul_pow,mul_pow,sq_sqrt hm.le,sq_sqrt (by positivity)]
  refine h.trans ((mul_le_mul_of_nonneg_left (grouped_conv S z N hr hi hm d)
    (mul_nonneg (by norm_num) (sum_nonneg fun i _ => degreeMass_nonneg _ _ _))).trans_eq ?_)
  unfold rows
  rw [bins S z N hr hi hm]
  ring

include hr hi hm in
theorem tail_list :
    |∑ d ∈ Icc 28 46, ∑ i ∈ rows N d, rowValue S z i| ≤
    √(PolynomialTest.mass S z N) * PolynomialTest.mass S z N *
      (Cost.Data.tails.map (Cost.Tail.term (shares S z N))).sum := by
  rw [list_eq,mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d hd =>
    grouped_tail S z N hr hi hm d (mem_Icc.mp hd).1)

theorem split_rows :
    PolynomialTest.cubic S z N = PolynomialTest.cubic S z (min N 27) +
      ∑ d ∈ Icc 28 46, ∑ i ∈ rows N d, rowValue S z i := by
  let T := (range (N+1)).filter (fun i => 28 ≤ i)
  have h : (∑ d ∈ Icc 28 46, ∑ i ∈ rows N d, rowValue S z i) =
      ∑ i ∈ T, rowValue S z i := by
    rw [← sum_fiberwise_of_maps_to (s := T) (g := capped) (t := Icc 28 46)
      (by intro i hi; have he := (mem_filter.mp hi).2; simp only [mem_Icc,capped]; omega)]
    apply sum_congr rfl
    intro d hd
    have he : rows N d = T.filter (fun i => capped i = d) := by
      ext i
      rw [mem_Icc] at hd
      simp only [rows,T,mem_filter,capped,mem_range]
      constructor
      · rintro ⟨h₁,h₂⟩
        exact ⟨⟨h₁,by omega⟩,h₂⟩
      · exact fun h => ⟨h.1.1,h.2⟩
    rw [he]
  rw [h]
  have ht : range (min N 27 + 1) = (range (N+1)).filter (fun i => ¬28 ≤ i) := by
    ext i
    simp only [mem_filter,mem_range]
    omega
  change (∑ i ∈ range (N+1), rowValue S z i) =
    (∑ i ∈ range (min N 27 + 1), rowValue S z i) + _
  rw [ht]
  symm
  rw [add_comm]
  exact sum_filter_add_sum_filter_not (range (N+1)) (fun i => 28 ≤ i) (rowValue S z)

end Strichartz.Free.Gauss.Zonal
