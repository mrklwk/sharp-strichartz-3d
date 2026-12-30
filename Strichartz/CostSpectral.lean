module

public import Strichartz.CostOutputs
import all Strichartz.CostOutputs
public import Strichartz.CostMoment
import all Strichartz.CostMoment
public import Strichartz.FourthTest
import all Strichartz.FourthTest

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Two sufficient conditions at cutoffs above four. For the first
one the quadratic data use the actual Laguerre integrals and the cubic
data are bounded separately by output group. For the second, remove
the entire degree-four contribution in packet coordinates. -/
noncomputable section
open Real Finset
namespace Strichartz.Free.Gauss.PolynomialTest
open Tensor Spectrum

def Spectral (m A B P : ℝ) : Prop :=
  ∃ (D : Finset Cost.Index) (w : Cost.Index → ℝ),
    (∀ j ∈ D, Allowed j.1 j.2) ∧ (∀ j ∈ D, 0 ≤ w j) ∧ (∑ j ∈ D, w j) = 1 ∧
    m*(Cost.Data.vector D w 1 + 2*Cost.Data.vector D w 3) ≤ P ∧
    A = m*(∑ j ∈ D, (∫ x, radialMode j.1 j.2 (3/5*x)^2 ∂gammaLaw)*w j) ∧
    Cost.Data.Contributions (Cost.Data.vector D w) m B

theorem Spectral.blocks {m A B P : ℝ} (h : Spectral m A B P) (hm : 0 ≤ m) :
    Blocks m A B P := by
  obtain ⟨D,w,hd,hw,hu,hc,rfl,hb⟩ := h
  refine ⟨_,Cost.Data.vector_nonneg D w hw,Cost.Data.vector_unit D w hd hu,
    hc,?_,hb.le hm⟩
  rw [← Cost.Data.radial_integral,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (Cost.Data.exact_quad D w hd hw) hm

theorem fourth_exact (S : Finset R3) (z : R3 → ℂ)
    (hr : Cancel S (fun x => (z x).re)) (hi : Cancel S (fun x => (z x).im)) :
    (cubic S z 4)^2 ≤ (5184/10000)^2*(degreeMass S z 2)^2*degreeMass S z 4 := by
  linarith only [Fourth.cauchy S z hr hi]

def Rest (S : Finset R3) (z : R3 → ℂ) (N : ℕ) : Prop :=
  (172/1000*(cubic S z N - cubic S z 4))^2 ≤ mass S z N *
    (remainder (mass S z N) (second S z N) -
      (255/10000*degreeMass S z 2+579/10000*degreeMass S z 4))^2

def Higher (P : Finset R3 → (R3 → ℂ) → ℕ → Prop) : Prop :=
  ∀ (S : Finset R3) (z : R3 → ℂ) (N : ℕ), 5 ≤ N →
    Cancel S (fun x => (z x).re) → Cancel S (fun x => (z x).im) →
    column S z ≤ 3/5 → 2 < mass S z N ∧ mass S z N < 809/191 → P S z N

def Expansion (S : Finset R3) (z : R3 → ℂ) (N : ℕ) :=
  Spectral (mass S z N) (second S z N) (cubic S z N) (column S z)

theorem higher_tests (h : Higher fun S z N => Expansion S z N ∨ Rest S z N) : Tests := by
  intro S z N hn hr hi hc hm
  rcases hn.eq_or_lt with h₄|h₅
  · subst N
    exact (four_valid S z hr hi hc).2
  rcases h S z N h₅ hr hi hc hm with ha|ha
  · exact ((Spectral.blocks ha ((by norm_num : (0:ℝ) ≤ 2).trans hm.1.le)).valid
      ((by norm_num : (0:ℝ) ≤ 2).trans hm.1.le) hc).2
  · exact (test_after_four S z N hn hr hi hc (fourth_exact S z hr hi) ha).2

theorem expansion_tests (h : Higher Expansion) : Tests :=
  higher_tests fun S z N hn hr hi hc hm => .inl (h S z N hn hr hi hc hm)

theorem remaining_tests (h : Higher Rest) : Tests :=
  higher_tests fun S z N hn hr hi hc hm => .inr (h S z N hn hr hi hc hm)

end Strichartz.Free.Gauss.PolynomialTest
