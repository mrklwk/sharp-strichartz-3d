module

public import Strichartz.FreeGroup
import all Strichartz.FreeGroup
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import all Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # The compact group of orthogonal changes of coordinates

Use the operator norm topology. The image among linear maps is exactly
the closed set of norm-preserving maps, by finite dimensionality.
The pullback on L² is continuous in the map and the input.
-/
noncomputable section
open MeasureTheory
namespace Strichartz.Free

abbrev Rotation := R3 ≃ₗᵢ[ℝ] R3

def rotationMap (A : Rotation) : R3 →L[ℝ] R3 :=
  A.toLinearIsometry.toContinuousLinearMap

instance rotationTopology : TopologicalSpace Rotation :=
  TopologicalSpace.induced rotationMap inferInstance

theorem rotation_inducing : Topology.IsInducing rotationMap := ⟨rfl⟩

theorem rotation_range :
    Set.range rotationMap =
      ⋂ x : R3, {A : R3 →L[ℝ] R3 | ‖A x‖ = ‖x‖} := by
  ext A
  rw [Set.mem_iInter]
  change A ∈ Set.range rotationMap ↔ ∀ x, ‖A x‖ = ‖x‖
  constructor
  · rintro ⟨B,rfl⟩ x
    exact B.norm_map x
  intro h
  let L : R3 →ₗᵢ[ℝ] R3 := ⟨A.toLinearMap,h⟩
  exact ⟨L.toLinearIsometryEquiv rfl,rfl⟩

instance rotationCompact : CompactSpace Rotation := by
  constructor
  rw [rotation_inducing.isCompact_iff,Set.image_univ]
  apply (isCompact_closedBall (0 : R3 →L[ℝ] R3) 1).of_isClosed_subset
  · rw [rotation_range]
    refine isClosed_iInter fun x => ?_
    have h : Continuous (fun T : R3 →L[ℝ] R3 => T x) := by fun_prop
    exact isClosed_eq h.norm (show Continuous (fun _ : R3 →L[ℝ] R3 => ‖x‖) from continuous_const)
  · rintro _ ⟨B,rfl⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    rw [one_mul]
    exact (B.norm_map x).le

def rotate (A : Rotation) (f : H) : H :=
  Lp.compMeasurePreserving A A.measurePreserving f

theorem rotate_ae (A : Rotation) (f : H) : ⇑(rotate A f) =ᵐ[volume] (⇑f ∘ A) :=
  Lp.coeFn_compMeasurePreserving f A.measurePreserving

theorem rotate_norm (A : Rotation) (f : H) : ‖rotate A f‖ = ‖f‖ :=
  Lp.norm_compMeasurePreserving f A.measurePreserving

theorem rotate_continuous (A : Rotation) : Continuous (rotate A) :=
  (Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ A A.measurePreserving).continuous

theorem continuous_rotate (f : H) : Continuous (fun A : Rotation => rotate A f) := by
  let g := fun A : Rotation => (⟨A,A.continuous⟩ : C(R3,R3))
  have hg : Continuous g :=
    ContinuousMap.continuous_of_continuous_uncurry g
      ((rotation_inducing.continuous.comp continuous_fst).clm_apply continuous_snd)
  exact continuous_const.compMeasurePreservingLp hg (fun A => A.measurePreserving) (by norm_num)

theorem rotate_composition (A B : Rotation) (f : H) :
    rotate B (rotate A f) = rotate (B.trans A) f := by
  apply Lp.ext
  filter_upwards [rotate_ae B (rotate A f),rotate_ae (B.trans A) f,
    B.measurePreserving.quasiMeasurePreserving.ae (rotate_ae A f)] with x hx hy hz
  exact hx.trans (hz.trans hy.symm)

theorem rotate_inverse (A : Rotation) (f : H) : rotate A.symm (rotate A f) = f := by
  rw [rotate_composition]
  apply Lp.ext
  simpa only [Function.comp_def,LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.apply_symm_apply]
    using rotate_ae (A.symm.trans A) f

end Strichartz.Free
