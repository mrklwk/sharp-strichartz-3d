module

public import Strichartz.LensGaussian
import all Strichartz.LensGaussian
public import Mathlib.MeasureTheory.Group.Integral
import all Mathlib.MeasureTheory.Group.Integral

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-!
# The Gaussian orbit in free spacetime

Taking absolute values removes the constant phase and modulation. Space
translations may depend on time, which also covers Galilean boosts.
-/
noncomputable section
open MeasureTheory Real
namespace Strichartz.Lens

def Orbit (u v : ℝ × Space → ℂ) : Prop :=
  ∃ (a b : ℝ) (shift : ℝ → Space), 0 < a ∧
    ∀ᵐ t ∂volume, ∀ᵐ x ∂volume, ‖u (t,x)‖ =
      a^(3/2:ℝ)*‖v (a^2*t+b,a • x + shift t)‖

theorem rescale_time (f : ℝ → ℝ) {r : ℝ} (hr : 0 < r) (b : ℝ) :
    (∫ t, f (r*t+b)) = r⁻¹ * ∫ t, f t := by
  let g := fun t => f (t+b)
  have hh : (∫ t, f (r*t+b)) = ∫ t, g t ∂Measure.map (fun t : ℝ => r • t) volume :=
    (integral_map_equiv (Homeomorph.smul (isUnit_iff_ne_zero.2 hr.ne').unit).toMeasurableEquiv g).symm
  rw [hh,Measure.map_addHaar_smul volume hr.ne',Module.finrank_self,pow_one,
    abs_of_pos (by positivity),integral_smul_measure,ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul,show (∫ t, g t) = ∫ t, f t from integral_add_right_eq_self f b]

theorem Orbit.integral {u v : ℝ × Space → ℂ} (h : Orbit u v) :
    (∫ t, slice u t) = ∫ t, slice v t := by
  obtain ⟨a,b,s,ha,h⟩ := h
  letI := haar
  have hx : ∀ᵐ t ∂volume, slice u t = a^2*slice v (a^2*t+b) := by
    filter_upwards [h] with t ht
    let g := fun x : Space => density (v (a^2*t+b,x))
    have he : slice u t = ∫ x : Space, a^5*g (a • x + s t) := by
      apply integral_congr_ae
      filter_upwards [ht] with x hx
      exact pow_scale ha hx
    rw [he,integral_const_mul,dilate (fun x => g (x+s t)) ha.ne',
      abs_of_pos (by positivity),integral_add_right_eq_self g (s t)]
    change a^5*((a^3)⁻¹*slice v (a^2*t+b)) = _
    field_simp
  have he : (∫ t, slice u t) = ∫ t, a^2*slice v (a^2*t+b) := integral_congr_ae hx
  rw [he,integral_const_mul,rescale_time (slice v) (by positivity : 0 < a^2) b]
  field_simp

theorem Orbit.mass_eq {u v : ℝ × Space → ℂ} (h : Orbit u v)
    (hu : Integrable (fun z => density (u z)))
    (hv : Integrable (fun z => density (v z))) : mass volume u = mass volume v := by
  change (∫ z, density (u z)) = ∫ z, density (v z)
  rw [Measure.volume_eq_prod] at hu hv ⊢
  rw [integral_prod _ hu,integral_prod _ hv]
  exact h.integral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {G : H} {E U : H → ℝ × Space → ℂ}

theorem Relates.gaussian (h : Relates U E) (L : Evolution normalized E)
    (hG : GroundState (E G)) {f : H} (hf : Orbit (U f) (U G)) :
    Strichartz.mass normalized (E f) = 1 := by
  have h₁ := h.mass L f
  have h₂ := h.mass L G
  have he := hf.mass_eq h₁.1 h₂.1
  rw [h₁.2,h₂.2,hG.mass_eq] at he
  exact mul_left_cancel₀ constant_pos.ne' he

end Strichartz.Lens
