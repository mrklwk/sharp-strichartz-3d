module

public import Strichartz.SharpGaussDiff
import all Strichartz.SharpGaussDiff
public import Strichartz.SharpGaussDominance
import all Strichartz.SharpGaussDominance

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Quadratic limits along complex exponential directions -/
noncomputable section
open MeasureTheory Real Filter
open scoped InnerProductSpace Topology
namespace Strichartz.Free.Gauss
variable {T : R3 → ℂ} {g : H} {r : ℝ}

theorem Envelope.tendstoE (he : Envelope g T r) (hr : 0 < r) (hT : Measurable T) :
    Tendsto (fun t => ∫ x, ‖g x‖^2 * ‖E t (T x)‖^2)
      (𝓝[≠] (0:ℝ)) (𝓝 (∫ x, ‖g x‖^2 * ‖T x‖^2)) := by
  have hm := (Lp.stronglyMeasurable g).measurable
  refine variation_limit (a := fun x => ‖g x‖^2) (W := fun t z => ‖E t z‖^2)
    (w := fun z => ‖z‖^2) (C := (4/r)^2) (by fun_prop) hT
    (fun t => by unfold E; fun_prop) hr ?_ ?_ (fun z => (E_limit z).norm.pow 2)
  · intro t ht z
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h := pow_le_pow_left₀ (norm_nonneg _) (E_le hr ht z) 2
    rw [mul_pow,← Real.exp_natCast_mul,show ↑(2:ℕ)*(r/2*‖z‖) = r*‖z‖ by ring] at h
    exact h
  · simpa only [sq,norm_mul,norm_norm] using he.dom g

theorem Envelope.tendstoD (he : Envelope g T r) (hr : 0 < r) (hT : Measurable T) (u : H) :
    Tendsto (fun t => ∫ x, ⟪u x,g x⟫_ℂ * D t (T x))
      (𝓝[≠] (0:ℝ)) (𝓝 (∫ x, ⟪u x,g x⟫_ℂ * (T x)^2)) := by
  have hm := (Lp.stronglyMeasurable g).measurable
  have hn := (Lp.stronglyMeasurable u).measurable
  refine variation_limit (a := fun x => ⟪u x,g x⟫_ℂ) (W := D) (w := fun z => z^2)
    (C := (4/r)^2) (by simp only [RCLike.inner_apply']; fun_prop) hT
    (fun t => by unfold D E; fun_prop) hr (fun _ h => D_le hr h) ?_ D_limit
  simpa only [RCLike.inner_apply',norm_mul,RCLike.norm_conj] using he.dom u

end Strichartz.Free.Gauss
