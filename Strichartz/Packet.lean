module

public import Strichartz.PacketOrbit
import all Strichartz.PacketOrbit
public import Strichartz.FreeProfile
import all Strichartz.FreeProfile

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-!
# Normalization and equality for the ordinary family of Gaussian data
-/
noncomputable section
open MeasureTheory Real
namespace Strichartz.Free
open Lens

/-- A characterization using only the initial function, with the
time-shifted Gaussian written as an ordinary complex exponential. -/
theorem gaussian_iff_explicit {f : H} :
    Gaussian f ↔ ∃ (a b : ℝ) (p q : R3) (c : ℂ), 0 < a ∧ ‖c‖ = 1 ∧
      ∀ᵐ x ∂volume, f x =
        c * ↑(a^(3/2:ℝ)) * carrier p x * (factor * amplitude (width b) *
          Complex.exp (-(π:ℂ)^2 * (↑‖a • x+q‖ : ℂ)^2 / width b)) := by
  constructor
  · rintro ⟨a,b,p,q,c,ha,hc,he⟩
    refine ⟨a,b,p,q,c,ha,hc,?_⟩
    filter_upwards [he,move_congr ha p q c (gaussian_flow b)] with x hx hy
    exact hx.trans (by simpa only [move] using hy)
  · rintro ⟨a,b,p,q,c,ha,hc,he⟩
    refine ⟨a,b,p,q,c,ha,hc,?_⟩
    filter_upwards [he,move_congr ha p q c (gaussian_flow b)] with x hx hy
    exact hx.trans (by simpa only [move] using hy.symm)

theorem Gaussian.unit {f : H} (hf : Gaussian f) : ‖f‖ = 1 := by
  obtain ⟨a,b,p,q,c,ha,hc,he⟩ := hf
  letI := Lens.haar
  let F : Lens.Space → ℝ := fun x => ‖flow b gaussian (coord x)‖^2
  have hf₀ : Profile gaussian := gaussian_flow_norm
  have hf₁ : (∫ x, F x) = 1 := by
    change (∫ x, ‖flow b gaussian (coord x)‖^2) = 1
    rw [← norm_square,flow_norm,hf₀.unit,one_pow]
  have he' : ‖f‖^2 = ∫ x : Lens.Space, a^3 * F (a • x + plain q) := by
    rw [norm_square]
    apply integral_congr_ae
    filter_upwards [coord_volume.quasiMeasurePreserving.ae he] with x hx
    unfold F
    rw [hx,move_norm ha _ _ hc,coord_affine,mul_pow,← Real.rpow_mul_natCast ha.le,
      show (3/2:ℝ)*(↑(2:ℕ)) = (↑(3:ℕ)) by norm_num,Real.rpow_natCast]
  rw [integral_const_mul,dilate (fun x => F (x+plain q)) ha.ne',abs_of_pos (by positivity),
    integral_add_right_eq_self F (plain q),hf₁,mul_one,mul_inv_cancel₀ (by positivity)] at he'
  nlinarith [norm_nonneg f]

theorem Gaussian.equality {f : H} (hf : Gaussian f) :
    (∫ z, ‖U f z‖^(10/3:ℝ)) = (1/2:ℝ)*(3/5:ℝ)^(3/2:ℝ) :=
  Profile.orbit (G := gaussian) gaussian_flow_norm hf.orbit

end Strichartz.Free
