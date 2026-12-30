module

public import Strichartz.Sharp3D
import all Strichartz.Sharp3D

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Direct comparison at a closest Gaussian

Weight the pointwise inequality by the Gaussian density. The two pure
moments vanish, and the noninteger power of the relative error integrates
to the full spacetime functional of the residual.
-/
noncomputable section
open MeasureTheory Real
namespace Strichartz.Free.Gauss
open Lens Variational

private theorem residual_density {f g : H} (hg : Gaussian g) (c : ℝ) :
    ∀ᵐ p ∂volume, density (U g p) * ‖rel f g c p‖^(10/3:ℝ) = density (U (res f g c) p) := by
  have hu := linear_U c (-1) f g
  rw [neg_one_smul,← sub_eq_add_neg] at hu
  filter_upwards [hg.nonzero_ae,hu] with p hp hq
  have he : rel f g c p * U g p = U (res f g c) p := by
    rw [res,hq,rel,sub_mul,div_mul_cancel₀ _ hp,one_mul]
    erw [Complex.real_smul,neg_one_smul ℝ (U g p),sub_eq_add_neg]
  rw [← he,density,density,norm_mul,Real.mul_rpow (norm_nonneg _) (norm_nonneg _),mul_comm]

theorem direct_integral
    (h : ∀ z : ℂ, ‖1+z‖^(10/3:ℝ) ≤ 1 + 10/3*z.re + 4/3*(z^2).re + 3*‖z‖^2 +
      8/3*(‖z‖^2*z.re) + 8/3*‖z‖^(10/3:ℝ))
    {f g : H} {c s : ℝ} (a : Closest f g c s) :
    (1+s)*(1+s)^(2/3:ℝ)*J f ≤ Lens.constant + 3*second f g c +
      8/3*third f g c + 8/3*J (res f g c) := by
  have hL := (finite f).const_mul ((1+s)*(1+s)^(2/3:ℝ))
  have h₁ := (real_power f g c (by decide : 1 ≤ 3)).const_mul (10/3:ℝ)
  have h₂ := (real_power f g c (by decide : 2 ≤ 3)).const_mul (4/3:ℝ)
  have ha := (abs_square f g c).const_mul (3:ℝ)
  have hb := (cubic f g c).const_mul (8/3:ℝ)
  have hr := (finite (res f g c)).const_mul (8/3:ℝ)
  have h₃ := (finite g).add h₁
  have h₄ := h₃.add h₂
  have h₅ := h₄.add ha
  have h₆ := h₅.add hb
  have hle : ∀ᵐ p ∂volume,
      (1+s)*(1+s)^(2/3:ℝ)*density (U f p) ≤
      density (U g p) +
      10/3*(density (U g p)*((rel f g c p)^1).re) +
      4/3*(density (U g p)*((rel f g c p)^2).re) +
      3*(density (U g p)*‖rel f g c p‖^2) +
      8/3*(density (U g p)*(‖rel f g c p‖^2*(rel f g c p).re)) +
      8/3*density (U (res f g c) p) := by
    filter_upwards [a.gauss.nonzero_ae,residual_density (f := f) a.gauss c] with p hp hres
    have hz := rel_eq (f := f) c hp
    have hh := mul_le_mul_of_nonneg_left (h (rel f g c p))
      (by unfold density; positivity : 0 ≤ density (U g p))
    rw [← density_scaled a.pos.le a.scale hz,pow_one,← hres]
    linarith only [hh]
  have hu := integral_mono_ae hL (h₆.add hr) hle
  rw [integral_add' h₆ hr,integral_add' h₅ hb,integral_add' h₄ ha,
    integral_add' h₃ h₂,integral_add' (finite g) h₁] at hu
  simp only [integral_const_mul] at hu
  have hzero := purePower_vanish a.gauss a.ip
  unfold purePower at hzero
  have heq : (∫ p, density (U g p)) = Lens.constant := a.gauss.value_eq
  rw [hzero 1 (by decide) (by decide),hzero 2 (by decide) (by decide),heq] at hu
  simpa only [mul_zero,add_zero,J,mass,density,second,third] using hu

end Strichartz.Free.Gauss
