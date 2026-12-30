module

public import Strichartz.SixTailLaw
import all Strichartz.SixTailLaw
public import Strichartz.SixBeta
import all Strichartz.SixBeta

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Extend the beta moment identity to an empty radial tail. In that
case the radial pushforward is simply the energy of one plane. -/
noncomputable section
open MeasureTheory
namespace Strichartz.Free.Stability.Six

theorem tail_radial_moment (n j : ℕ) {f : ℝ → ℂ} (hf : Measurable f)
    (hi : Integrable (fun z : Plane₂ × ℝ => (↑‖z.1‖:ℂ)^(2*j) * f (‖z.1‖^2/2+z.2))
      (V.prod (tailLaw n))) :
    Integrable (fun s : ℝ => (2*(s:ℂ))^j / (↑((n+j).choose j):ℂ) * f s) (law n) ∧
    (∫ z : Plane₂ × ℝ, (↑‖z.1‖:ℂ)^(2*j) * f (‖z.1‖^2/2+z.2) ∂V.prod (tailLaw n)) =
      ∫ s, (2*(s:ℂ))^j / (↑((n+j).choose j):ℂ) * f s ∂law n := by
  cases n with
  | succ n => exact ⟨radial_moment_integrable n j hf hi,radial_moment n j hf hi⟩
  | zero =>
    let G := fun s : ℝ => (2*(s:ℂ))^j * f s
    have hm : Measurable G := Measurable.mul (by fun_prop) hf
    have he : (fun x : Plane₂ => (↑‖x‖:ℂ)^(2*j) * f (‖x‖^2/2+0)) =
        G ∘ (fun x : Plane₂ => ‖x‖^2/2) := by
      ext x
      simp only [G,Function.comp_apply,add_zero,Complex.ofReal_div,Complex.ofReal_pow,
        Complex.ofReal_ofNat,pow_mul,mul_div_cancel₀ _ (by norm_num : (2:ℂ) ≠ 0)]
    have hx : Measurable (fun x : Plane₂ => (x,(0:ℝ))) := by fun_prop
    rw [tailLaw,Measure.prod_dirac] at hi
    have ht := (integrable_map_measure hi.aestronglyMeasurable hx.aemeasurable).mp hi
    change Integrable (fun x : Plane₂ => (↑‖x‖:ℂ)^(2*j) * f (‖x‖^2/2+0)) V at ht
    rw [he] at ht
    simp only [zero_add,Nat.choose_self,Nat.cast_one,div_one]
    refine ⟨(energy_base.integrable_comp hm.aestronglyMeasurable).mp ht,?_⟩
    rw [tailLaw,Measure.prod_dirac,integral_map hx.aemeasurable hi.aestronglyMeasurable]
    change (∫ x : Plane₂, (↑‖x‖:ℂ)^(2*j) * f (‖x‖^2/2+0) ∂V) = ∫ s, G s ∂law 0
    rw [he,← energy_base.map_eq,integral_map energy_base.measurable.aemeasurable
      hm.aestronglyMeasurable]
    rfl

end Strichartz.Free.Stability.Six
