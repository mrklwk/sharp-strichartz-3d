module

public import Strichartz.PolarCoord
import all Strichartz.PolarCoord
public import Strichartz.PolarDouble
import all Strichartz.PolarDouble

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # The average of a reflected displacement is angular averaging -/
noncomputable section
open MeasureTheory Real Set
open scoped InnerProductSpace
namespace Strichartz.Free.Polar
open Lens
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem double_angle {g : ℝ → E} (hp : Function.Periodic g (2*π)) (d : ℝ) :
    (∫ θ, g (2*θ+d) ∂angle) = ∫ θ, g θ ∂angle := by
  rw [angle,integral_smul_measure,integral_smul_measure,period,double_shift hp]

theorem exists_phase (x : Plane₂) : ∃ φ : ℝ, point (‖x‖^2,φ) = x := by
  let c : ℂ := ⟨x.fst,x.snd⟩
  have hn : ‖x‖ = ‖c‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [WithLp.prod_norm_sq_eq_of_L2,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs,
      ← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    simp only [c,sq]
  refine ⟨c.arg,?_⟩
  apply WithLp.ofLp_injective 2
  simp only [point,WithLp.ofLp_toLp,Real.sqrt_sq (norm_nonneg _),hn,
    Complex.norm_mul_cos_arg,Complex.norm_mul_sin_arg]
  rfl

theorem reflect_point (ρ φ θ : ℝ) :
    point (ρ,φ) - (2*⟪point (ρ,φ),point (1,θ)⟫_ℝ) • point (1,θ) =
      point (ρ,2*θ+(π-φ)) := by
  have h (x y : ℝ) : ⟪x,y⟫_ℝ = y*x := rfl
  rw [show 2*θ+(π-φ) = (2*θ-φ)+π by ring]
  apply WithLp.ofLp_injective 2
  apply Prod.ext <;>
    simp [point,WithLp.prod_inner_apply,h,Real.cos_sub,Real.sin_sub,
      Real.cos_add_pi,Real.sin_add_pi,Real.sin_two_mul]
  · rw [Real.cos_two_mul]
    ring
  · rw [Real.cos_two_mul_eq_one_sub]
    ring

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem periodic_point (f : Plane₂ → E) (ρ : ℝ) :
    Function.Periodic (fun θ => f (point (ρ,θ))) (2*π) := by
  intro θ
  simp only [point,Real.cos_add_two_pi,Real.sin_add_two_pi]

theorem reflection_average (x : Plane₂) (f : Plane₂ → E) :
    (∫ θ, f (x - (2*⟪x,point (1,θ)⟫_ℝ) • point (1,θ)) ∂angle) =
      ∫ θ, f (point (‖x‖^2,θ)) ∂angle := by
  obtain ⟨φ,hφ⟩ := exists_phase x
  refine Eq.trans ?_ (double_angle (periodic_point f (‖x‖^2)) (π-φ))
  refine integral_congr_ae (ae_of_all _ fun θ => ?_)
  dsimp only
  rw [← reflect_point,hφ]

end Strichartz.Free.Polar
