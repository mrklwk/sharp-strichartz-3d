module

public import Strichartz.SharpGaussFamily
import all Strichartz.SharpGaussFamily
public import Strichartz.SharpGaussLimit
import all Strichartz.SharpGaussLimit

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Removing normalization and the choice of spacetime representative

The Gaussian implication in the equality statement holds unconditionally.
The converse uses the classification at unit norm. The upper bound uses
only the value of the variational supremum. All spacetime integrals here
use Lebesgue measure in the Euclidean spatial coordinates.
-/
noncomputable section
open MeasureTheory
namespace Strichartz.Free
open Lens Variational SmoothMax

theorem ExponentialGaussian.smul {f : H} (h : ExponentialGaussian f)
    {c : ℂ} (hc : c ≠ 0) : ExponentialGaussian (c • f) := by
  obtain ⟨C,a,b,hC,ha,he⟩ := h
  refine ⟨c*C,a,b,mul_ne_zero hc hC,ha,?_⟩
  filter_upwards [he,Lp.coeFn_smul c f] with x hx hx'
  rw [hx',Pi.smul_apply,smul_eq_mul,hx,mul_assoc]

private theorem normalize_data {f : H} (hf : f ≠ 0) :
    ∃ g : H, ‖g‖ = 1 ∧ J f = ‖f‖^(10/3:ℝ) * J g ∧
      (ExponentialGaussian g ↔ ExponentialGaussian f) := by
  have hn := norm_pos_iff.mpr hf
  have hc : (↑‖f‖:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn.ne'
  let g := (↑‖f‖:ℂ)⁻¹ • f
  have hg : ‖g‖ = 1 := by
    rw [show g = (↑‖f‖:ℂ)⁻¹ • f from rfl,norm_smul,norm_inv,Complex.norm_real,
      Real.norm_of_nonneg hn.le,inv_mul_cancel₀ hn.ne']
  have he : (↑‖f‖:ℂ) • g = f := smul_inv_smul₀ hc f
  have hs := Variational.scale ‖f‖ hn.le g
  rw [he] at hs
  refine ⟨g,hg,hs,?_,fun h => h.smul (inv_ne_zero hc)⟩
  intro h
  exact he ▸ h.smul hc

theorem ExponentialGaussian.sharp_mass {f : H} (h : ExponentialGaussian f)
    (hf : f ≠ 0) : J f = constant * ‖f‖^(10/3:ℝ) := by
  obtain ⟨g,hg,hs,hiff⟩ := normalize_data hf
  rw [hs,((hiff.mpr h).gaussian hg).value_eq,mul_comm]

namespace Gauss

theorem equality_of_exact (he : value J = constant)
    (h : ∀ g : H, ‖g‖ = 1 → J g = value J → Gaussian g) {f : H} (hf : f ≠ 0) :
    J f = constant * ‖f‖^(10/3:ℝ) ↔ ExponentialGaussian f := by
  refine ⟨?_,fun hg => hg.sharp_mass hf⟩
  intro heq
  obtain ⟨g,hg,hs,hiff⟩ := normalize_data hf
  have hn := norm_pos_iff.mpr hf
  rw [hs,mul_comm constant,← he] at heq
  have he' := mul_left_cancel₀ (by positivity : ‖f‖^(10/3:ℝ) ≠ 0) heq
  exact hiff.mp (h g hg he').exponential

variable {f : H} {u : ℝ × R3 → ℂ}

/-- The Euclidean integral is finite for any jointly measurable version. -/
theorem spacetime_mass (hm : Measurable u)
    (hu : ∀ᵐ t ∂volume, (fun x => u (t,x)) =ᵐ[volume] ⇑(flow t f)) :
    Integrable (fun z => ‖u z‖^(10/3:ℝ)) ∧ (∫ z, ‖u z‖^(10/3:ℝ)) = J f := by
  have hp := (MeasurePreserving.id (volume : Measure ℝ)).prod coord_volume
  rw [← Measure.volume_eq_prod,← Measure.volume_eq_prod] at hp
  have hrep : Measurable (fun z => ‖rep f z‖^(10/3:ℝ)) :=
    (version f).1.norm.pow_const _
  have hi := (hp.integrable_comp hrep.aestronglyMeasurable).mp (finite f)
  have he : (fun z => ‖u z‖^(10/3:ℝ)) =ᵐ[volume] (fun z => ‖rep f z‖^(10/3:ℝ)) := by
    filter_upwards [unique_version hm hu] with z hz
    rw [hz]
  refine ⟨hi.congr he.symm,(integral_congr_ae he).trans ?_⟩
  rw [← hp.map_eq]
  exact integral_map hp.aemeasurable (by rw [hp.map_eq]; exact hi.1)

/-- Upper bound, also valid at zero, independent of the classification. -/
theorem spacetime_bound (he : value J = constant) (hm : Measurable u)
    (hu : ∀ᵐ t ∂volume, (fun x => u (t,x)) =ᵐ[volume] ⇑(flow t f)) :
    (∫ z, ‖u z‖^(10/3:ℝ)) ≤ (1/2:ℝ)*(3/5:ℝ)^(3/2:ℝ) * ‖f‖^(10/3:ℝ) :=
  (spacetime_mass hm hu).2.trans_le (mass_of_exact he f)

/-- The spacetime inequality and explicit equality family for nonzero data. -/
theorem spacetime_sharp (he : value J = constant)
    (h : ∀ g : H, ‖g‖ = 1 → J g = value J → Gaussian g) (hf : f ≠ 0)
    (hm : Measurable u)
    (hu : ∀ᵐ t ∂volume, (fun x => u (t,x)) =ᵐ[volume] ⇑(flow t f)) :
    Integrable (fun z => ‖u z‖^(10/3:ℝ)) ∧
    (∫ z, ‖u z‖^(10/3:ℝ)) ≤ (1/2:ℝ)*(3/5:ℝ)^(3/2:ℝ) * ‖f‖^(10/3:ℝ) ∧
    ((∫ z, ‖u z‖^(10/3:ℝ)) = (1/2:ℝ)*(3/5:ℝ)^(3/2:ℝ) * ‖f‖^(10/3:ℝ) ↔
      ExponentialGaussian f) := by
  obtain ⟨hi,hmass⟩ := spacetime_mass hm hu
  rw [hmass]
  exact ⟨hi,mass_of_exact he f,equality_of_exact he h hf⟩

/-- The same statement with the spatial integral taken first. -/
theorem iterated_sharp (he : value J = constant)
    (h : ∀ g : H, ‖g‖ = 1 → J g = value J → Gaussian g) (hf : f ≠ 0)
    (hm : Measurable u)
    (hu : ∀ᵐ t ∂volume, (fun x => u (t,x)) =ᵐ[volume] ⇑(flow t f)) :
    (∀ᵐ t ∂volume, Integrable (fun x => ‖u (t,x)‖^(10/3:ℝ))) ∧
    Integrable (fun t => ∫ x, ‖u (t,x)‖^(10/3:ℝ)) ∧
    (∫ t : ℝ, ∫ x : R3, ‖u (t,x)‖^(10/3:ℝ)) ≤
      (1/2:ℝ)*(3/5:ℝ)^(3/2:ℝ) * ‖f‖^(10/3:ℝ) ∧
    ((∫ t : ℝ, ∫ x : R3, ‖u (t,x)‖^(10/3:ℝ)) =
      (1/2:ℝ)*(3/5:ℝ)^(3/2:ℝ) * ‖f‖^(10/3:ℝ) ↔ ExponentialGaussian f) := by
  obtain ⟨hi,hb,heq⟩ := spacetime_sharp he h hf hm hu
  rw [Measure.volume_eq_prod] at hi hb heq
  rw [integral_prod _ hi] at hb heq
  exact ⟨hi.prod_right_ae,hi.integral_prod_left,hb,heq⟩

end Gauss
end Strichartz.Free
