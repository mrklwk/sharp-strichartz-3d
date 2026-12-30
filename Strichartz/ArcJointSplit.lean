module

public import Strichartz.ArcJointMoments
import all Strichartz.ArcJointMoments

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Decomposition of the signed square with a free coefficient k. -/
noncomputable section
open MeasureTheory
namespace Strichartz
namespace Schmidt.Joint
def A (a t k : ℝ) := 2*t*(1-a*w t-k)
def Q (a β t k : ℝ) := (1-a*w t)^2-k^2 - 17/10*A a t k + β*(w t)^2

private theorem split_sq (v r : ℂ) (t l k : ℝ) :
    ‖l • v + t • r‖^2 = (l^2-k^2)*‖v‖^2 +
      (2*t*(l-k))*(star v * r).re + ‖k • v + t • r‖^2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.smul_re, Complex.smul_im, smul_eq_mul, Complex.mul_re, Complex.star_def,
    Complex.conj_re, Complex.conj_im]
  ring

theorem split_point (a β k : ℝ) (f v r : ℂ) {t c : ℝ} (hc : c^2 = w t)
    (he : c • f = v + t • r) :
    ‖v‖^(4/3 : ℝ)*‖c • f-(a*c^2) • v‖^2 +
        (β*(w t)^2)*‖v‖^(10/3 : ℝ) =
    Q a β t k*‖v‖^(10/3 : ℝ) +
    A a t k*(17/10*‖v‖^(10/3 : ℝ) + ‖v‖^(4/3 : ℝ)*(star v * r).re) +
    ‖v‖^(4/3 : ℝ)*‖k • v + t • r‖^2 := by
  have hm : ‖v‖ ^ (10/3 : ℝ) = ‖v‖ ^ (4/3 : ℝ) * ‖v‖^2 := by
    rw [← Real.rpow_add_natCast' (norm_nonneg v) (by norm_num : (4/3 : ℝ) + ↑(2 : ℕ) ≠ 0)]
    norm_num
  have hv : c • f-(a*c^2) • v = (1-a*w t) • v + t • r := by
    rw [he, hc]
    simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  rw [hv, split_sq v r t (1-a*w t) k, hm]
  unfold Q A
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

def quad (k : ℝ) (μ : Measure Ω) (v r : Ω → ℂ) (t : ℝ) :=
  ∫ s, ‖v s‖^(4/3 : ℝ)*‖k • v s + t • r s‖^2 ∂μ

variable {f v r : Ω → ℂ} {c t : ℝ}

theorem integrated (a β k : ℝ)
    (hc : c^2 = w t)
    (he : ∀ᵐ s ∂μ, c • f s = v s + t • r s)
    (hv : Integrable (fun s => ‖v s‖^(10/3:ℝ)) μ)
    (hp : ∀ b : ℝ, Integrable (fun s => ‖f s + b • (c • v s)‖^(10/3:ℝ)) μ)
    (hf : ∀ a b : ℝ, Integrable (fun s => ‖a • v s + b • r s‖^(10/3:ℝ)) μ) :
    square μ f v c (a) + (β*(w t)^2)*Strichartz.mass μ v =
    Q a β t k*Strichartz.mass μ v + A a t k*(17/10*Strichartz.mass μ v + cross μ v r) + quad k μ v r t := by
  have h₁ := mixed_scaled_integrable (a := a) (f := f) (c := c) hv hp
  have h₂ := hv.const_mul (β*(w t)^2)
  have h₃ := hv.const_mul (Q a β t k)
  have h₄ := hv.const_mul (17/10)
  have h₅ := euler_integrable (μ := μ) (f := v) (g := r)
    (fun b => by simpa only [Complex.real_smul, Complex.ofReal_one, one_mul] using hf 1 b)
  have h₆ := mixed_integrable (w := fun s => k • v s + t • r s)
    hv (hf _ _)
  have h₇ := (h₄.add h₅).const_mul (A a t k)
  have hi := integral_congr_ae (μ := μ) (he.mono
    (fun s hs => split_point a β k (f s) (v s) (r s) hc hs))
  simp only [Pi.add_apply] at h₇
  have h₈ := h₃.add h₇
  change Integrable (fun s => Q a β t k*‖v s‖^(10/3 : ℝ) +
    A a t k*(17/10*‖v s‖^(10/3 : ℝ) + ‖v s‖^(4/3 : ℝ)*(star (v s) * r s).re)) μ at h₈
  rw [integral_add h₁ h₂, integral_add h₈ h₆, integral_add h₃ h₇] at hi
  simp only [integral_const_mul, integral_add h₄ h₅] at hi
  exact hi

end Schmidt.Joint
namespace Free.Decomposition
open Lens Variational SmoothMax
variable {F : H} {ι : Type} (d : Decomposition F ι) [Nonempty ι] {n : ℕ}

theorem joint_split (a β k : ℝ) :
    square volume (U F) (U d.G) d.first⁻¹ (a) +
      (β*(Schmidt.w d.t)^2)*J d.G =
    Schmidt.Joint.Q a β d.t k*J d.G + Schmidt.Joint.A a d.t k*(17/10*J d.G +
      Schmidt.cross volume (U d.G) (U d.R)) + Schmidt.Joint.quad k volume (U d.G) (U d.R) d.t := by
  refine Schmidt.Joint.integrated a β k d.first_scale d.scaled_evolution (finite d.G) ?_ ?_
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


end Free.Decomposition
end Strichartz
