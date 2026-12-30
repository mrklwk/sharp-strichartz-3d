module

public import Strichartz.HermiteTimeEstimates
import all Strichartz.HermiteTimeEstimates
public import Strichartz.HermiteSelection
import all Strichartz.HermiteSelection

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Spatial parity cancellation at each time for arbitrary L² data. -/
noncomputable section
open MeasureTheory Real Polynomial Finset Filter
open scoped ComplexConjugate InnerProductSpace Topology
namespace Strichartz.Free.Gauss.Line.Fock.Basis

variable {a : ℂ} (ha : 0 < a.re) (c : ℂ)

theorem evolved_form_parity_disjoint (P : ℝ[X]) (t : ℝ) (f g : LineH)
    (hfg : ∀ m n : ℕ, m%2=n%2 →
      conj ((shifted ha c).repr f m)*(shifted ha c).repr g n=0) :
    evolvedForm P a c t f g=0 := by
  have hz (N : ℕ) : evolvedForm P a c t (hermitePartial ha c N f)
      (hermitePartial ha c N g)=0 := by
    rw [hermitePartial,hermitePartial,evolved_form_finite]
    apply sum_eq_zero
    intro m hm
    apply sum_eq_zero
    intro n hn
    by_cases h : m%2=n%2
    · rw [hfg m n h,zero_mul]
    · rw [evolved_form_entry ha,polynomial_matrix_parity P m n h,mul_zero,mul_zero]
  have h := partial_form_tendsto ha c P f g t
  simp only [hz] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

theorem evolved_form_even_odd (P : ℝ[X]) (t : ℝ) (f g : LineH)
    (hf : ∀ n, ¬Even n → (shifted ha c).repr f n=0)
    (hg : ∀ n, Even n → (shifted ha c).repr g n=0) :
    evolvedForm P a c t f g=0 ∧ evolvedForm P a c t g f=0 := by
  constructor
  · apply evolved_form_parity_disjoint ha c
    intro m n h
    by_cases hm : Even m
    · have hn : Even n := Nat.even_iff.mpr (h ▸ Nat.even_iff.mp hm)
      rw [hg n hn,mul_zero]
    · rw [hf m hm,map_zero,zero_mul]
  · apply evolved_form_parity_disjoint ha c
    intro m n h
    by_cases hn : Even n
    · have hm : Even m := Nat.even_iff.mpr (h ▸ Nat.even_iff.mp hn)
      rw [hg m hm,map_zero,zero_mul]
    · rw [hf n hn,mul_zero]

theorem evolved_form_add_diagonal (P : ℝ[X]) (t : ℝ) (f g : LineH)
    (hfg : evolvedForm P a c t f g=0) (hgf : evolvedForm P a c t g f=0) :
    evolvedForm P a c t (f+g) (f+g)=
      evolvedForm P a c t f f+evolvedForm P a c t g g := by
  change ⟪DimFlow.evolve t (f+g),movingPolynomialAct P a c t (DimFlow.evolve t (f+g))⟫_ℂ = _
  rw [map_add,map_add,inner_add_left,inner_add_right,inner_add_right]
  change (evolvedForm P a c t f f+evolvedForm P a c t f g)+
    (evolvedForm P a c t g f+evolvedForm P a c t g g)=_
  rw [hfg,hgf,add_zero,zero_add]

omit ha in
theorem evolved_form_add_right (P : ℝ[X]) (t : ℝ) (f g h : LineH) :
    evolvedForm P a c t f (g+h)=evolvedForm P a c t f g+evolvedForm P a c t f h := by
  change ⟪DimFlow.evolve t f,movingPolynomialAct P a c t (DimFlow.evolve t (g+h))⟫_ℂ = _
  rw [map_add,map_add,inner_add_right]
  rfl

theorem ground_odd_coefficient (z : ℂ) (n : ℕ) (hn : ¬Even n) :
    (shifted ha c).repr (z • unitPacket ha c) n=0 := by
  have hn' : n ≠ 0 := by rintro rfl; exact hn (by decide)
  rw [← shifted_zero ha c,map_smul]
  simp [HilbertBasis.repr_self,lp.single_apply,Ne.symm hn']

end Strichartz.Free.Gauss.Line.Fock.Basis
