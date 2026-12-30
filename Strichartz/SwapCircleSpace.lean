module

public import Strichartz.SwapCircleGeom
import all Strichartz.SwapCircleGeom
public import Strichartz.PolarAverage
import all Strichartz.PolarAverage
public import Strichartz.UniqueMomentum
import all Strichartz.UniqueMomentum

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # The reflected average is a function of sum and energy -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace
namespace Strichartz.Free
open Lens

theorem circleReflect_measurable : Measurable (Function.uncurry circleReflect) := by
  have h : Continuous (Function.uncurry circleReflect) := by
    unfold Function.uncurry circleReflect circleDir
    fun_prop
  exact h.measurable

theorem circleReflect_momentum (θ : ℝ) (x : Plane₂ × Plane₂) :
    pairMomentum (circleReflect θ x) = pairMomentum x := by
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · change (circleReflect θ x).1 + (circleReflect θ x).2 = x.1+x.2
    unfold circleReflect
    dsimp
    abel
  · change -2*π*‖(circleReflect θ x).1‖^2 + -2*π*‖(circleReflect θ x).2‖^2 =
      -2*π*‖x.1‖^2 + -2*π*‖x.2‖^2
    rw [← mul_add,circleReflect_norm,mul_add]

def differenceEnergy (z : Spacetime Plane₂) : ℝ := -z.snd/π - ‖z.fst‖^2

theorem differenceEnergy_pair (x : Plane₂ × Plane₂) :
    differenceEnergy (pairMomentum x) = ‖x.1-x.2‖^2 := by
  change -(-2*π*‖x.1‖^2 + -2*π*‖x.2‖^2)/π - ‖x.1+x.2‖^2 = _
  rw [sub_eq_iff_eq_add,add_comm (‖x.1-x.2‖^2),parallelogram_law_with_norm ℝ]
  field_simp
  ring

def fromDifference (z : Spacetime Plane₂) (d : Plane₂) : Plane₂ × Plane₂ :=
  ((1/2:ℝ) • (z.fst+d),(1/2:ℝ) • (z.fst-d))

theorem fromDifference_reflection (x : Plane₂ × Plane₂) (θ : ℝ) :
    fromDifference (pairMomentum x)
      (x.1-x.2 - (2*⟪x.1-x.2,Polar.point (1,θ)⟫_ℝ) • Polar.point (1,θ)) =
      circleReflect θ x := by
  have he : Polar.point (1,θ) = circleDir θ := by simp [Polar.point,circleDir]
  have hx : (pairMomentum x).fst = x.1+x.2 := rfl
  rw [he]
  apply Prod.ext <;> simp only [fromDifference,hx,circleReflect] <;> module

def circleMeanFn (g : Plane₂ × Plane₂ → ℂ) (z : Spacetime Plane₂) : ℂ :=
  ∫ θ, g (fromDifference z (Polar.point (differenceEnergy z,θ))) ∂angle

theorem circleMeanFn_measurable {g : Plane₂ × Plane₂ → ℂ} (hg : Measurable g) :
    Measurable (circleMeanFn g) := by
  have hc : Continuous (fun p : Spacetime Plane₂ × ℝ =>
      fromDifference p.1 (Polar.point (differenceEnergy p.1,p.2))) := by
    unfold fromDifference differenceEnergy Polar.point
    fun_prop
  exact (hg.comp hc.measurable).stronglyMeasurable.integral_prod_right' (ν := angle) |>.measurable

theorem circleMeanFn_pair (g : Plane₂ × Plane₂ → ℂ) (x : Plane₂ × Plane₂) :
    (∫ θ, g (circleReflect θ x) ∂angle) = circleMeanFn g (pairMomentum x) := by
  rw [circleMeanFn,differenceEnergy_pair]
  refine Eq.trans ?_ (Polar.reflection_average (x.1-x.2) (fun y => g (fromDifference (pairMomentum x) y)))
  simp only [fromDifference_reflection]

end Strichartz.Free
