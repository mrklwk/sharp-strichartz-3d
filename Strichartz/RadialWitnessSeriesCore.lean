module

public import Strichartz.OrthogonalEnergy
import all Strichartz.OrthogonalEnergy
public import Mathlib.Analysis.SpecificLimits.Normed
import all Mathlib.Analysis.SpecificLimits.Normed

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # An exact orthonormal geometric series criterion

Coefficient identification together with exact norm saturation proves
vector equality; no completeness of the radial subspace is assumed. -/
noncomputable section
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Stability.SixProbe.RadialWitness

theorem geometric_orthonormal_series {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {e : ℕ → E} {u : E} {z : ℂ}
    (he : Orthonormal ℂ e) (hz : ‖z‖<1)
    (hc : ∀ n : ℕ, ⟪e n,u⟫_ℂ=z^n)
    (hn : ‖u‖^2=(1-‖z‖^2)⁻¹) : HasSum (fun n : ℕ => z^n • e n) u := by
  have hs : Summable (fun n : ℕ => z^n • e n) := by
    apply Summable.of_norm
    simpa only [norm_smul,norm_pow,he.norm_eq_one,mul_one] using
      summable_geometric_of_lt_one (norm_nonneg z) hz
  let v : E := ∑' n : ℕ, z^n • e n
  have hv : HasSum (fun n : ℕ => z^n • e n) v := hs.hasSum
  have hvc (n : ℕ) : ⟪e n,v⟫_ℂ=z^n := by
    have hi := hv.mapL (innerSL ℂ (e n))
    apply hi.unique
    convert (hasSum_ite_eq n (z^n)) using 1
    ext i
    simp only [innerSL_apply_apply,inner_smul_right,orthonormal_iff_ite.mp he]
    by_cases h : n=i
    · subst i
      simp
    · simp [h,Ne.symm h]
  have hz2 : ‖z‖^2<1 := by nlinarith [norm_nonneg z]
  have hvn : ‖v‖^2=(1-‖z‖^2)⁻¹ := by
    have hmass := Strichartz.Space.orthogonal_energy he hv
    apply hmass.unique
    convert (hasSum_geometric_of_lt_one (sq_nonneg ‖z‖) hz2) using 1
    ext n
    rw [norm_pow,pow_right_comm]
  have hperp (n : ℕ) : ⟪u-v,e n⟫_ℂ=0 := by
    apply inner_eq_zero_symm.mp
    rw [inner_sub_right,hc,hvc,sub_self]
  have horth : ⟪u-v,v⟫_ℂ=0 := by
    have hi := hv.mapL (innerSL ℂ (u-v))
    apply hi.unique
    apply hasSum_zero.congr_fun
    intro n
    simp only [innerSL_apply_apply,inner_smul_right,hperp,mul_zero]
  have hp := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero v (u-v)
    (inner_eq_zero_symm.mp horth)
  rw [add_sub_cancel] at hp
  have hu : u=v := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    (show ‖u-v‖^2=0 by nlinarith only [hp,hn,hvn])))
  rw [hu]
  exact hv

end Strichartz.Free.Stability.SixProbe.RadialWitness
