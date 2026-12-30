module

public import Strichartz.ZonalEstimate
import all Strichartz.ZonalEstimate
public import Strichartz.ZonalPrice
import all Strichartz.ZonalPrice

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The low-degree portion of the certificate has a homogeneous form
independent of any higher input masses. -/
noncomputable section
open Finset Real
namespace Strichartz.Free.Gauss.PolynomialTest
open Zonal Tensor

def LowBound (S : Finset R3) (z : R3 → ℂ) (N : ℕ) :=
  |cubic S z N| ≤ (Cost.Data.bids.map
    (Cost.Bid.term (Cost.Data.vector (support N) (raw S z)))).sum

def LowTests :=
  ∀ (S : Finset R3) (z : R3 → ℂ) (N : ℕ), 5 ≤ N → N ≤ 27 →
    Cancel S (fun x => (z x).re) → Cancel S (fun x => (z x).im) → LowBound S z N

theorem low_estimate (h : LowTests) (S : Finset R3) (z : R3 → ℂ) (N : ℕ) (hn : 5 ≤ N)
    (hr : Cancel S (fun x => (z x).re)) (hi : Cancel S (fun x => (z x).im))
    (hm : 0 < mass S z N) :
    |cubic S z (min N 27)| ≤ √(mass S z N) * mass S z N *
      (Cost.Data.bids.map (Cost.Bid.term (shares S z N))).sum := by
  have hl := h S z (min N 27) (by omega) (by omega) hr hi
  unfold LowBound at hl
  refine hl.trans (Cost.sum_dom hm.le (Cost.Data.vector_nonneg _ _
    (fun i _ => raw_nonneg _ _ i)) ?_ _)
  intro i
  unfold shares Cost.Data.vector Cost.Data.amount fractions
  rw [mul_sum]
  simp only [mul_div_cancel₀ _ hm.ne']
  apply sum_le_sum_of_subset_of_nonneg _ (fun j _ _ => raw_nonneg S z j)
  rintro ⟨n,l⟩ hj
  simp only [mem_filter,mem_support] at hj ⊢
  exact ⟨⟨hj.1.1.trans (min_le_left _ _),hj.1.2⟩,hj.2⟩
end Strichartz.Free.Gauss.PolynomialTest
