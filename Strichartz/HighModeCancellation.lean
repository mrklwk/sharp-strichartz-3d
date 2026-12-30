module

public import Strichartz.MultiplierTimeRefined
import all Strichartz.MultiplierTimeRefined

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Orthogonality to the leading line factor forces high-mode mass
in every remaining line coefficient. -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Gauss.Line.Fock.Basis
open Strichartz.Schmidt.Replace

variable {a : ℂ} (ha : 0 < a.re) (c : ℂ)

theorem hermite_select_self (K : Set ℕ) (f : LineH)
    (hf : ∀ n, n ∉ K → (shifted ha c).repr f n=0) :
    hermiteSelect ha c K f=f := by
  classical
  apply (shifted ha c).repr.injective
  ext n
  rw [hermite_select_repr]
  by_cases hn : n ∈ K
  · exact Set.indicator_of_mem hn _
  · rw [Set.indicator_of_notMem hn,hf n hn]

theorem hermite_selected_pair_right (K : Set ℕ) (f g : LineH)
    (hf : ∀ n, n ∉ K → (shifted ha c).repr f n=0) :
    ⟪f,hermiteSelect ha c K g⟫_ℂ=⟪f,g⟫_ℂ := by
  have h := hermite_select_orthogonal ha c K f g
  rw [hermite_select_self ha c K f hf] at h
  conv => rhs; rw [← hermite_select_partition ha c K g,inner_add_right,h,add_zero]

theorem forced_high_mass (α : ℂ) (w r : LineH)
    (hw : ∀ n, n<3 → (shifted ha c).repr w n=0)
    (hr : ⟪α • unitPacket ha c+w,r⟫_ℂ=0) :
    ‖α‖^2*‖⟪unitPacket ha c,r⟫_ℂ‖^2 ≤
      ‖w‖^2*‖hermiteSelect ha c highModes r‖^2 := by
  have hp := hermite_selected_pair_right ha c highModes w r
    (fun n hn => hw n (by simpa only [highModes,Set.mem_setOf_eq,not_le] using hn))
  have he : ⟪w,hermiteSelect ha c highModes r⟫_ℂ=
      -conj α*⟪unitPacket ha c,r⟫_ℂ := by
    rw [hp]
    rw [inner_add_left,inner_smul_left] at hr
    linear_combination hr
  have h := pow_le_pow_left₀ (norm_nonneg ⟪w,hermiteSelect ha c highModes r⟫_ℂ)
    (norm_inner_le_norm (𝕜:=ℂ) w (hermiteSelect ha c highModes r)) 2
  rwa [he,norm_mul,norm_neg,Complex.norm_conj,mul_pow,mul_pow] at h

end Strichartz.Free.Gauss.Line.Fock.Basis
