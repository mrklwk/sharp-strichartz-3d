module

public import Strichartz.SmoothBound
import all Strichartz.SmoothBound
public import Strichartz.SmoothTests
import all Strichartz.SmoothTests
public import Strichartz.Split
import all Strichartz.Split

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Splitting the signed square for a free input

The decomposition and the flow are both unsmoothed. The scale is fixed by
the first Schmidt coefficient. The identity uses only finiteness and
linearity of the flow and thus requires no extremizer.
-/
noncomputable section
open MeasureTheory
namespace Strichartz.Free.Decomposition
namespace ProductSplit
open Strichartz.Schmidt
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {f v r : Ω → ℂ} {c t : ℝ}

private theorem integrated
    (hc : c^2 = w t)
    (he : ∀ᵐ s ∂μ, c • f s = v s + t • r s)
    (hv : Integrable (fun s => ‖v s‖^(10/3:ℝ)) μ)
    (hp : ∀ b : ℝ, Integrable (fun s => ‖f s + b • (c • v s)‖^(10/3:ℝ)) μ)
    (hf : ∀ a b : ℝ, Integrable (fun s => ‖a • v s + b • r s‖^(10/3:ℝ)) μ) :
    square μ f v c (3/20) + (81/2000*(w t)^2)*Strichartz.mass μ v =
    Q t*Strichartz.mass μ v + A t*(17/10*Strichartz.mass μ v + cross μ v r) + quad μ v r t := by
  have h₁ := mixed_scaled_integrable (a := 3/20) (f := f) (c := c) hv hp
  have h₂ := hv.const_mul (81/2000*(w t)^2)
  have h₃ := hv.const_mul (Q t)
  have h₄ := hv.const_mul (17/10)
  have h₅ := euler_integrable (μ := μ) (f := v) (g := r)
    (fun b => by simpa only [Complex.real_smul, Complex.ofReal_one, one_mul] using hf 1 b)
  have h₆ := mixed_integrable (w := fun s => (j t*Schmidt.R t) • v s + t • r s)
    hv (hf _ _)
  have h₇ := (h₄.add h₅).const_mul (A t)
  have hi := integral_congr_ae (μ := μ) (he.mono
    (fun s hs => split_point (f s) (v s) (r s) hc hs))
  simp only [Pi.add_apply] at h₇
  have h₈ := h₃.add h₇
  change Integrable (fun s => Q t*‖v s‖^(10/3 : ℝ) +
    A t*(17/10*‖v s‖^(10/3 : ℝ) + ‖v s‖^(4/3 : ℝ)*(star (v s) * r s).re)) μ at h₈
  rw [integral_add h₁ h₂, integral_add h₈ h₆, integral_add h₃ h₇] at hi
  simp only [integral_const_mul, integral_add h₄ h₅] at hi
  exact hi

end ProductSplit

open Lens Variational
variable {F : H} {ι : Type} (d : Decomposition F ι)

theorem first_scale : (d.first⁻¹)^2 = Schmidt.w d.t := by
  have h := d.first_pos
  rw [Schmidt.w,d.tail_ratio_sq,inv_pow]
  field_simp
  ring

variable [Nonempty ι]

theorem scaled_input : d.first⁻¹ • F = d.G + d.t • d.R := by
  have h : d.t * d.tail⁻¹ = d.first⁻¹ := by
    have ht := d.tail_pos
    have hf := d.first_pos
    unfold t
    field_simp
  rw [R,smul_smul,h,smul_sub,inv_smul_smul₀ d.first_pos.ne',add_sub_cancel]

theorem scaled_evolution :
    ∀ᵐ z ∂volume, d.first⁻¹ • U F z = U d.G z + d.t • U d.R z := by
  have h := linear_U d.first⁻¹ 0 F F
  have h' := linear_U 1 d.t d.G d.R
  rw [zero_smul,add_zero] at h
  rw [one_smul,← d.scaled_input] at h'
  filter_upwards [h,h'] with z hz hz'
  have h₀ : d.first⁻¹ • U F z + (0:ℝ) • U F z = d.first⁻¹ • U F z :=
    (congrArg (d.first⁻¹ • U F z + ·) (zero_smul ℝ (U F z))).trans (add_zero _)
  have h₁ : (1:ℝ) • U d.G z + d.t • U d.R z = U d.G z + d.t • U d.R z :=
    congrArg (· + d.t • U d.R z) (one_smul ℝ (U d.G z))
  exact (hz.trans h₀).symm.trans (hz'.trans h₁)

theorem free_split :
    square volume (U F) (U d.G) d.first⁻¹ (3/20) +
      (81/2000*(Schmidt.w d.t)^2)*J d.G =
    Schmidt.Q d.t*J d.G + Schmidt.A d.t*(17/10*J d.G +
      Schmidt.cross volume (U d.G) (U d.R)) + Schmidt.quad volume (U d.G) (U d.R) d.t := by
  refine ProductSplit.integrated d.first_scale d.scaled_evolution (finite d.G) ?_ ?_
  · intro b
    have hl := linear_U 1 (b*d.first⁻¹) F d.G
    rw [one_smul] at hl
    refine (finite (F + (b*d.first⁻¹) • d.G)).congr ?_
    filter_upwards [hl] with z hz
    apply congrArg density
    exact hz.trans (congrArg₂ (· + ·) (one_smul ℝ (U F z))
      (smul_smul b d.first⁻¹ (U d.G z)).symm)
  · intro a b
    refine (finite (a • d.G + b • d.R)).congr ?_
    filter_upwards [linear_U a b d.G d.R] with z hz
    exact congrArg density hz

end Strichartz.Free.Decomposition
