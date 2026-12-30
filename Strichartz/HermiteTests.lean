module

public import Strichartz.HermitePrune
import all Strichartz.HermitePrune
public import Strichartz.HermiteFrame
import all Strichartz.HermiteFrame

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Finite tests for the planar table

Only degrees below twice the row cutoff require matrix inequalities.
In the outer range a single inequality of rational quantities per
surviving block suffices. In particular no square roots occur in the
outer test. The quartic test includes every low-degree correction through
the single remaining mass parameter. -/
noncomputable section
namespace Strichartz.Free.Stability.Hermite
open Finset

namespace Row
variable (r : Row)

def Short := ∀ (a b : ℕ), 15 ≤ a+b → a+b < 2*r.cutoff →
  ∀ (f : Index → ℂ), supported f →
    projected a b (square f a b) ≤
      ∑ i ∈ box a b, r.diagWeight a b i * ‖square f a b i‖^2

def Outer := ∀ (a b : ℕ), 2*r.cutoff ≤ a+b → a+b < 1944 → 1/27 < p (a+b) b →
  r.z (a,b)*(1-p (a+b) b + (∑ i ∈ box a b, r.reciprocal a b i)/2) ≤ (1-p (a+b) b)^2

theorem middle_from_tests (hr : r.check=true) (hc : 0 < (r.bound:ℝ))
    (hs : r.Short) (ho : r.Outer) : r.Middle := by
  intro a b hn hu f hf
  rcases lt_or_ge (a+b) (2*r.cutoff) with h|h
  · exact hs a b hn h f hf
  rcases le_or_gt (p (a+b) b) (1/27) with hp|hp
  · exact r.thin hr a b h hp _
  have hn' : (a,b) ≠ (0,0) := by simp; omega
  have hp' := p_lt (show 3 ≤ a+b by omega) b
  have hz : 0 ≤ r.z (a,b) := by
    exact div_nonneg (add_nonneg (r.x_pos _) (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hp'.le)))
      (sq_nonneg _)
  have hi : r.Positive a b := by
    intro i hi _
    simp only [box,mem_product,mem_range] at hi
    exact lt_of_lt_of_le (by positivity : 0 < (r.bound:ℝ)/27)
      (r.margin hr i (other a b i) (by simp only [other]; omega))
  exact r.column_test a b hn'
    (r.scalar_implies_column a b hn' ⟨hi,hz,hp',ho a b h hu hp⟩) f hf

end Row

def Tests := ∀ j : ℕ, j < 11 → (row j).Quartic ∧ (row j).Short ∧ (row j).Outer

theorem Tests.blocks (ht : Tests) : FiniteBlocks := by
  intro j hj
  obtain ⟨hq,hs,ho⟩ := ht j hj
  exact ⟨hq,(row j).middle_from_tests (checked j hj) (positive_bound j hj) hs ho⟩

theorem table_of_tests (hf : Frames) (ht : Tests) : Table :=
  table_of_frames hf ht.blocks

end Strichartz.Free.Stability.Hermite
