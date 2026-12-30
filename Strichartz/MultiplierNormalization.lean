module

public import Strichartz.FiniteMultiplierAssembly
import all Strichartz.FiniteMultiplierAssembly

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Exact normalization of the multiplier by the Gaussian Strichartz
value. No comparison or decimal approximation is used. -/
noncomputable section
open MeasureTheory Real Polynomial
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free
open Lens Gauss.Line.Fock Gauss.Line.Fock.Basis Gauss.OscTime
  Strichartz.Schmidt.Replace Strichartz.GaussianMoments
set_option maxHeartbeats 1200000

theorem gaussian_multiplier_constant : constant^3*kappa^3=(1/32:ℝ) := by
  have h : (3/5:ℝ)^(9/2:ℝ)*(5/3:ℝ)^(9/2:ℝ)=1 := by
    rw [← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3/5) (by norm_num : (0:ℝ) ≤ 5/3)]
    norm_num
  rw [constant,kappa_cube,mul_pow,← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 3/5)]
  norm_num only [Nat.cast_ofNat,show (3/2:ℝ)*3=9/2 by norm_num]
  nlinarith only [h]

variable {a : ℂ} (ha : 0 < a.re) (c : ℂ)

include ha in
theorem gaussian_time_scale (t : ℝ) : μ a t=2*(nu a t)^2/π := by
  rw [nu_sq ha,Complex.normSq_eq_norm_sq]
  change 2*a.re/(π*‖denom a t‖^2)=2*(a.re/‖denom a t‖^2)/π
  ring

theorem coordinate_cube (s : ℝ) : coordinate s^3=(exp (-s^2))^2 := by
  unfold coordinate
  rw [← Real.exp_natCast_mul,← Real.exp_natCast_mul]
  congr 1
  push_cast
  ring

theorem gaussian_multiplier_density (g : PlaneH) (z : ℝ × Plane) : ∀ᵐ y : ℝ ∂volume,
    constant*(μ a z.1*kappa*(planeMassParameter a g z)^(2/3:ℝ)*
      coordinate (nu a z.1*(y-center a c z.1)))=
      ‖planeRep g z*lineFlow z.1 (unitPacket ha c) y‖^(4/3:ℝ) := by
  have hG := flow_ground_sq ha c z.1
  rw [shift_zero] at hG
  filter_upwards [hG] with y hy
  let s := nu a z.1*(y-center a c z.1)
  have hy' : ‖lineFlow z.1 (unitPacket ha c) y‖^2=nu a z.1/√π*exp (-s^2) := by
    rw [hy]
    simp only [s,mul_pow,neg_mul]
  have hX := plane_mass_parameter_nonneg ha g z
  have hX₃ : ((planeMassParameter a g z)^(2/3:ℝ))^3=(planeMassParameter a g z)^2 := by
    rw [← Real.rpow_mul_natCast hX]
    norm_num
  have hR₃ : (‖planeRep g z*lineFlow z.1 (unitPacket ha c) y‖^(4/3:ℝ))^3=
      ‖planeRep g z*lineFlow z.1 (unitPacket ha c) y‖^4 := by
    rw [← Real.rpow_mul_natCast (norm_nonneg _)]
    norm_num
  apply (pow_left_inj₀ (mul_nonneg constant_pos.le
    (mul_nonneg (mul_nonneg (mul_nonneg (μ_pos ha z.1).le kappa_pos.le)
      (Real.rpow_nonneg hX _)) (coordinate_pos _).le))
        (Real.rpow_nonneg (norm_nonneg _) _) (by decide : (3:ℕ)≠0)).mp
  rw [hR₃]
  change (constant*(μ a z.1*kappa*(planeMassParameter a g z)^(2/3:ℝ)*coordinate s))^3=_
  calc
    _ = (constant^3*kappa^3)*μ a z.1*(μ a z.1*planeMassParameter a g z)^2*coordinate s^3 := by
      simp only [mul_pow,hX₃]
      ring
    _ = (1/32:ℝ)*μ a z.1*(4*‖planeRep g z‖^2)^2*(exp (-s^2))^2 := by
      rw [gaussian_multiplier_constant,plane_mass_parameter_cancel ha,coordinate_cube]
    _ = ‖planeRep g z‖^4*(nu a z.1/√π*exp (-s^2))^2 := by
      rw [gaussian_time_scale ha,mul_pow (nu a z.1/√π),div_pow,Real.sq_sqrt pi_pos.le]
      ring
    _ = ‖planeRep g z*lineFlow z.1 (unitPacket ha c) y‖^4 := by
      rw [← hy',norm_mul,mul_pow]
      ring

theorem normalized_section_integral {ι : Type} (S : Finset ι) (g : PlaneH)
    (p : ι → PlaneH) (b : ι → ℂ) (w : ι → LineH) (z : ℝ × Plane) :
    constant*finiteMultiplier ha c S g p b w z=
      ∫ y : ℝ, ‖planeRep g z*lineFlow z.1 (unitPacket ha c) y‖^(4/3:ℝ)*
        ‖lineFlow z.1 (finiteSection S p (fun i => b i • unitPacket ha c+w i) z.1 z.2) y‖^2 := by
  simp only [finiteMultiplier,sectionTimeForm,evolved_form_quadratic,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,movingWeight,Polynomial.eval_X]
  rw [← integral_const_mul,← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [gaussian_multiplier_density ha c g z] with y hy
  rw [← hy]
  ring


theorem finite_multiplier_physical {ι : Type} (S : Finset ι) (g : PlaneH)
    (p : ι → PlaneH) (hp : Orthonormal ℂ p) (b : ι → ℂ) (w : ι → LineH)
    (hw : ∀ i ∈ S,⟪unitPacket ha c,w i⟫_ℂ=0) :
    let L := fun z : ℝ × Plane =>
      ∫ y : ℝ, ‖planeRep g z*lineFlow z.1 (unitPacket ha c) y‖^(4/3:ℝ)*
        ‖lineFlow z.1 (finiteSection S p (fun i => b i • unitPacket ha c+w i) z.1 z.2) y‖^2
    Integrable L ∧ (∫ z : ℝ × Plane,L z) ≤ constant*(
      A*(∫ z : ℝ × Plane,4*‖planeRep g z‖^2*‖finiteScalar S p b z.1 z.2‖^2)+
      B*(∑ i ∈ S,‖b i‖^2)+
      E*(∫ z : ℝ × Plane,4*‖planeRep g z‖^2*‖finiteSection S p w z.1 z.2‖^2)+
      ∑ i ∈ S,∫ t : ℝ,multiplierEnergy ha c (w i) t) := by
  dsimp only
  simp_rw [← normalized_section_integral ha c S g p b w]
  obtain ⟨hi,hb⟩ := finite_multiplier_assembly ha c S g p hp b w hw
  exact ⟨hi.const_mul constant,by
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hb constant_pos.le⟩

end Strichartz.Free
