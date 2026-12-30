module

public import Strichartz.HermiteTimeSeries
import all Strichartz.HermiteTimeSeries

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Orthogonal selection of any set of actual shifted Hermite modes. -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace
namespace Strichartz.Free.Gauss.Line.Fock.Basis

variable {a : ℂ} (ha : 0 < a.re) (c : ℂ)

theorem hermite_selected_mem (K : Set ℕ) (f : LineH) :
    Memℓp (K.indicator ((shifted ha c).repr f)) 2 := by
  classical
  apply memℓp_gen
  have hs : Summable (fun n => ‖K.indicator ((shifted ha c).repr f) n‖^2) := by
    apply (hermite_coeff_summable ha c f).of_nonneg_of_le
    · intro n; exact sq_nonneg _
    · intro n
      by_cases hn : n ∈ K <;> simp [Set.indicator,hn]
  simpa using hs

def hermiteSelect (K : Set ℕ) (f : LineH) : LineH :=
  (shifted ha c).repr.symm ⟨K.indicator ((shifted ha c).repr f),hermite_selected_mem ha c K f⟩

theorem hermite_select_repr (K : Set ℕ) (f : LineH) (n : ℕ) :
    (shifted ha c).repr (hermiteSelect ha c K f) n =
      K.indicator ((shifted ha c).repr f) n := by
  unfold hermiteSelect
  rw [LinearIsometryEquiv.apply_symm_apply]
  rfl

theorem hermite_select_outside (K : Set ℕ) (f : LineH) (n : ℕ) (hn : n ∉ K) :
    (shifted ha c).repr (hermiteSelect ha c K f) n = 0 := by
  rw [hermite_select_repr,Set.indicator_of_notMem hn]

theorem hermite_select_zero (K : Set ℕ) (f : LineH) (n : ℕ)
    (hn : (shifted ha c).repr f n = 0) :
    (shifted ha c).repr (hermiteSelect ha c K f) n = 0 := by
  classical
  rw [hermite_select_repr]
  by_cases hk : n ∈ K <;> simp [Set.indicator,hk,hn]

theorem hermite_select_partition (K : Set ℕ) (f : LineH) :
    hermiteSelect ha c K f+hermiteSelect ha c Kᶜ f = f := by
  classical
  apply (shifted ha c).repr.injective
  ext n
  simp only [map_add,lp.coeFn_add,Pi.add_apply,hermite_select_repr]
  by_cases hk : n ∈ K <;> simp [Set.indicator,hk]

theorem hermite_select_orthogonal (K : Set ℕ) (f g : LineH) :
    ⟪hermiteSelect ha c K f,hermiteSelect ha c Kᶜ g⟫_ℂ = 0 := by
  classical
  rw [← (shifted ha c).repr.inner_map_map,lp.inner_eq_tsum]
  have hz (n : ℕ) :
      ⟪(shifted ha c).repr (hermiteSelect ha c K f) n,
        (shifted ha c).repr (hermiteSelect ha c Kᶜ g) n⟫_ℂ = 0 := by
    simp only [hermite_select_repr]
    by_cases hk : n ∈ K <;> simp [Set.indicator,hk]
  simp only [hz,tsum_zero]

theorem hermite_select_norms (K : Set ℕ) (f : LineH) :
    ‖hermiteSelect ha c K f‖^2+‖hermiteSelect ha c Kᶜ f‖^2 = ‖f‖^2 := by
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    (hermiteSelect ha c K f) (hermiteSelect ha c Kᶜ f)
    (hermite_select_orthogonal ha c K f f)
  rw [hermite_select_partition] at h
  simpa only [← sq] using h.symm

end Strichartz.Free.Gauss.Line.Fock.Basis
