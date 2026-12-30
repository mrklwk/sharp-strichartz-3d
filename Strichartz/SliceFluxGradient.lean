module

public import Strichartz.ProjectFactorFock
import all Strichartz.ProjectFactorFock
public import Mathlib.Analysis.InnerProductSpace.Calculus
import all Mathlib.Analysis.InnerProductSpace.Calculus

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # The directional derivative of a Fock overlap

The identity is valid even at a zero of A. The logarithmic derivative
is multiplied by the squared norm before cancelling the denominator. -/
noncomputable section
open MeasureTheory Real Filter Set
open scoped InnerProductSpace ComplexConjugate Topology
namespace Strichartz.Slice
open Projection.Model

private theorem tower : IsScalarTower ℝ ℂ ℂ := ⟨fun r z w => by simp [Complex.real_smul,mul_assoc]⟩

variable {A : ℂ → ℂ} {χ : ℝ → ℝ}

theorem realSmooth (ha : Differentiable ℂ A) : ContDiff ℝ 1 A :=
  @ContDiff.restrict_scalars ℝ _ ℂ _ _ ℂ _ _ A 1 ℂ _ _ _ tower _ tower ha.contDiff

theorem realDeriv {z : ℂ} (ha : DifferentiableAt ℂ A z) :
    HasFDerivAt A ((ContinuousLinearMap.toSpanSingleton ℂ (deriv A z)).restrictScalars ℝ) z :=
  @HasFDerivAt.restrictScalars ℝ _ ℂ _ _ ℂ _ _ _ tower ℂ _ _ _ tower A _ z
    ha.hasDerivAt.hasFDerivAt

theorem smooth_overlap (ha : Differentiable ℂ A) : ContDiff ℝ 1 (overlap A) := by
  have h : ContDiff ℝ 1 A := realSmooth ha
  have hn : ContDiff ℝ 1 (fun z : ℂ => ‖z‖^2) := contDiff_norm_sq ℝ
  exact hn.neg.exp.mul (h.norm_sq ℝ)

private theorem inner_re (x y : ℂ) : ⟪x,y⟫_ℝ = (y*conj x).re := by
  rw [real_inner_eq_re_inner ℂ,RCLike.inner_apply]
  rfl

private theorem cancellation (u d v : ℂ) :
    (v*d*conj u).re = ‖u‖^2*((d/u)*v).re := by
  have he : v*d*conj u = ((‖u‖^2:ℝ):ℂ)*((d/u)*v) := by
    rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
    by_cases h : u = 0
    · simp [h]
    field_simp
  rw [he,Complex.re_ofReal_mul]

theorem span_real (w v : ℂ) :
    ((ContinuousLinearMap.toSpanSingleton ℂ w).restrictScalars ℝ) v = v*w := rfl

theorem gradient (ha : Differentiable ℂ A) (z v : ℂ) :
    fderiv ℝ (overlap A) z v = 2*overlap A z*((deriv A z / A z - conj z)*v).re := by
  have h₁ := ((hasFDerivAt_id (𝕜:=ℝ) z).norm_sq.neg.exp)
  have h₂ := (realDeriv (ha z)).norm_sq
  have hd : HasFDerivAt (overlap A) _ z := h₁.mul h₂
  rw [hd.fderiv]
  simp only [_root_.add_apply,_root_.smul_apply,
    ContinuousLinearMap.comp_apply,span_real,
    _root_.neg_apply,
    ContinuousLinearMap.id_apply,innerSL_apply_apply,Pi.neg_apply,id_eq,smul_eq_mul,
    two_smul,inner_re,cancellation,overlap]
  rw [sub_mul,Complex.sub_re,mul_comm (conj z)]
  ring

theorem chain (ha : Differentiable ℂ A) (hc : ContDiff ℝ 1 χ) (z v : ℂ) :
    fderiv ℝ (fun w => χ (overlap A w)) z v =
      deriv χ (overlap A z) * (2*overlap A z*((deriv A z / A z - conj z)*v).re) := by
  have hd := (hc.differentiable one_ne_zero (overlap A z)).hasDerivAt.comp_hasFDerivAt z
    ((smooth_overlap ha).differentiable one_ne_zero z).hasFDerivAt
  change fderiv ℝ (χ ∘ overlap A) z v = _
  rw [hd.fderiv,_root_.smul_apply,smul_eq_mul,gradient ha]

end Strichartz.Slice
