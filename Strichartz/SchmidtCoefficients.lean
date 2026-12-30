module

public import Strichartz.PlanarCrossTerm
import all Strichartz.PlanarCrossTerm
public import Strichartz.LeaderFull
import all Strichartz.LeaderFull

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Exact planar coefficients of the actual Schmidt remainder. The
series and its squared norm are proved without a finite-rank assumption. -/
noncomputable section
open MeasureTheory Real Filter
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free
open ProductL2
set_option maxHeartbeats 1200000

def planeEmbedding (G : LineH) : PlaneH →L[ℂ] H :=
  joinL2.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (((tensorMap volume volume).flip G).mkContinuous ‖G‖
      (fun p => (norm_tensor p G).trans_le (mul_comm _ _).le))

theorem planeEmbedding_apply (G : LineH) (p : PlaneH) :
    planeEmbedding G p=separatedInput p G := rfl

def planeCoefficient (G : LineH) : H →L[ℂ] PlaneH := (planeEmbedding G).adjoint

theorem planeCoefficient_inner (G : LineH) (p : PlaneH) (f : H) :
    ⟪p,planeCoefficient G f⟫_ℂ=⟪separatedInput p G,f⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_right _ _ _

theorem planeCoefficient_factor (G v : LineH) (p : PlaneH) :
    planeCoefficient G (separatedInput p v)=⟪G,v⟫_ℂ • p := by
  apply ext_inner_left ℂ
  intro q
  rw [planeCoefficient_inner,factor_inner,inner_smul_right,mul_comm]

namespace Decomposition
variable {F : H} {ι : Type} (d : Decomposition F ι)
local notation "o₁" => (Sum.inl () : Unit ⊕ ι)

theorem normalized_remainder_series :
    HasSum (fun i : ι => (d.b i:ℂ) • separatedInput (d.g (.inr i)) (d.v (.inr i))) d.R := by
  have h := d.tail_series.const_smul (d.tail⁻¹:ℝ)
  change HasSum _ d.R at h
  refine h.congr_fun fun i => ?_
  rw [Complex.coe_smul,Complex.coe_smul,b,div_eq_mul_inv,mul_comm]
  exact mul_smul (d.tail⁻¹:ℝ) (d.a (.inr i)) _

theorem remainder_coefficient_series (G : LineH) :
    HasSum (fun i : ι => ((d.b i:ℂ)*⟪G,d.v (.inr i)⟫_ℂ) • d.g (.inr i))
      (planeCoefficient G d.R) := by
  have h := (planeCoefficient G).hasSum d.normalized_remainder_series
  simpa only [map_smul,planeCoefficient_factor,smul_smul] using h

theorem remainder_coefficient_orthogonal (G : LineH) :
    ⟪d.g o₁,planeCoefficient G d.R⟫_ℂ=0 := by
  have h := (innerSL ℂ (d.g o₁)).hasSum (d.remainder_coefficient_series G)
  apply h.unique
  apply hasSum_zero.congr_fun
  intro i
  simp only [innerSL_apply_apply,inner_smul_right]
  rw [d.plane.inner_eq_zero (by simp : o₁≠Sum.inr i),mul_zero]

theorem remainder_coefficient_energy (G : LineH) :
    HasSum (fun i : ι => d.b i^2*‖⟪G,d.v (.inr i)⟫_ℂ‖^2) (‖planeCoefficient G d.R‖^2) := by
  have hp : Orthonormal ℂ (fun i : ι => d.g (.inr i)) :=
    d.plane.comp Sum.inr Sum.inr_injective
  have h := Strichartz.Space.orthogonal_energy hp (d.remainder_coefficient_series G)
  simpa only [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs] using h

variable [Nonempty ι]

theorem normalized_remainder_mass : HasSum (fun i : ι => d.b i^2) 1 := by
  have ht := d.tail_pos
  have he : d.tail^2=1-d.first^2 :=
    Real.sq_sqrt (Real.sqrt_pos.mp ht).le
  have h := d.tail_mass.div_const (d.tail^2)
  rw [← he,div_self (pow_pos ht 2).ne'] at h
  simpa only [b,div_pow] using h

theorem normalized_remainder_plane :
    HasSum (fun i : ι => d.b i^2*d.X o₁ (.inr i)) d.mixedPlane := by
  have ht : d.t≠0 := (div_pos d.tail_pos d.first_pos).ne'
  have h := d.mean_tail.div_const (d.t^2)
  rw [mul_div_cancel_left₀ _ (pow_ne_zero 2 ht)] at h
  refine h.congr_fun fun i => ?_
  unfold b t
  have hf := d.first_pos.ne'
  have hr := d.tail_pos.ne'
  field_simp

theorem normalized_remainder_deficit :
    HasSum (fun i : ι => d.b i^2*(1/2-d.X o₁ (.inr i))) (1/2-d.mixedPlane) := by
  have h := (d.normalized_remainder_mass.mul_right (1/2:ℝ)).sub d.normalized_remainder_plane
  simpa only [one_mul,mul_sub] using h

end Decomposition
end Strichartz.Free
