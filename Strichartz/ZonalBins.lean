module

public import Strichartz.ZonalEstimate
import all Strichartz.ZonalEstimate
public import Strichartz.ZonalCatalog
import all Strichartz.ZonalCatalog

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The hundred angular columns recover each degree exactly below
46, and the remaining degrees are accounted for by one tail bin. -/
noncomputable section
namespace Strichartz.Free.Gauss.Zonal
open PolynomialTest Tensor Spectrum Finset

variable (S : Finset R3) (z : R3 → ℂ) (N : ℕ)

theorem raw_bins (hr : Cancel S (fun x => (z x).re)) (hi : Cancel S (fun x => (z x).im))
    (d : ℕ) :
    (∑ i ∈ range (N+1) with capped i = d, degreeMass S z i) =
      ∑ p ∈ support N with capped (2*p.1+p.2) = d, raw S z p := by
  let b := fun p : Cost.Index => if capped (2*p.1+p.2) = d then (1:ℝ) else 0
  have h := (reindex N (fun p => b p * raw S z p)).trans (restrict_sum hr hi N b)
  rw [sum_filter,sum_filter]
  refine Eq.trans ?_ (h.trans ?_)
  · refine sum_congr rfl fun i _ => ?_
    simp only [degreeMass,G_eq,← sum_add_distrib,raw]
    by_cases hd : capped i = d
    · rw [if_pos hd]
      refine sum_congr rfl fun n hn => ?_
      rw [mem_range] at hn
      simp [b,show 2*n+(i-2*n)=i by omega,hd]
    · rw [if_neg hd]
      symm
      refine sum_eq_zero fun n hn => ?_
      rw [mem_range] at hn
      simp [b,show 2*n+(i-2*n)=i by omega,hd]
  · simp only [b,ite_mul,one_mul,zero_mul]

theorem bins (hr : Cancel S (fun x => (z x).re)) (hi : Cancel S (fun x => (z x).im))
    (hm : 0 < PolynomialTest.mass S z N) (d : ℕ) :
    (∑ i ∈ range (N+1) with capped i = d, degreeMass S z i) =
      PolynomialTest.mass S z N * Cost.val (shares S z N) (bag d) := by
  rw [raw_bins S z N hr hi d,shares,group_bag (support N) _ (fun p hp => (mem_filter.mp hp).2),mul_sum]
  exact sum_congr rfl fun p _ => (mul_div_cancel₀ (raw S z p) hm.ne').symm

theorem bins_nn (hm : 0 < PolynomialTest.mass S z N) (d : ℕ) :
    0 ≤ Cost.val (shares S z N) (bag d) := by
  rw [shares,group_bag (support N) _ (fun p hp => (mem_filter.mp hp).2)]
  exact sum_nonneg fun p _ => div_nonneg (raw_nonneg S z p) hm.le

end Strichartz.Free.Gauss.Zonal
