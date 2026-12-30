module

public import Strichartz.LineHeight
import all Strichartz.LineHeight
public import Strichartz.PlanarSectionTime
import all Strichartz.PlanarSectionTime
public import Strichartz.MixedDerivativeScalar
import all Strichartz.MixedDerivativeScalar

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Finiteness and homogeneity of the actual planar mixed moment. -/
noncomputable section
open MeasureTheory Real
namespace Strichartz.Free.LineScalar
open Lens Extract Variational
set_option maxHeartbeats 1400000

def density (g : PlaneH) (t : ℝ) :=
  (Strichartz.mass volume (fun x => planeRep g (t,x)))^(3/2:ℝ)

theorem density_measurable (g : PlaneH) : Measurable (density g) :=
  (((planeRep_measurable g).norm.pow_const (10/3:ℝ)).stronglyMeasurable.integral_prod_right').measurable.pow_const _

theorem sqrt_cube {s : ℝ} (hs : 0 ≤ s) : (√s)^3=s^(3/2:ℝ) := by
  rw [Real.sqrt_eq_rpow,← Real.rpow_mul_natCast hs]
  norm_num

theorem density_eq (g : PlaneH) (t : ℝ) :
    density g t=(√(Strichartz.mass volume (fun x => planeRep g (t,x))))^3 := by
  exact (sqrt_cube (integral_nonneg fun _ => by positivity)).symm

theorem density_unit_integrable {g : PlaneH} (hg : ‖g‖=1) : Integrable (density g) := by
  have hP := (plane_moment g hg).1
  refine (hP.integral_prod_left.const_mul (1/4:ℝ)).mono'
    (density_measurable g).aestronglyMeasurable ?_
  filter_upwards [hP.prod_right_ae] with t ht
  obtain ⟨h₁,h₂⟩ := plane_unit hg t
  let m := Strichartz.mass volume (fun x => planeRep g (t,x))
  have hm : 0 ≤ m := integral_nonneg fun _ => by positivity
  have hh := young_slice (sqrt_nonneg m) h₁ h₂ ht
  have he : m*√m=(√m)^3 := by rw [pow_succ,Real.sq_sqrt hm]
  rw [Real.norm_of_nonneg (by unfold density; positivity),density_eq]
  change (√m)^3 ≤ _
  change 3*(m*√m) ≤ _ at hh
  rw [he] at hh
  linarith only [hh]

theorem density_smul_ae (c : ℂ) (g : PlaneH) :
    density (c • g)=ᵐ[volume] fun t => ‖c‖^5*density g t := by
  have h := planeRep_smul c g
  rw [Measure.volume_eq_prod] at h
  filter_upwards [Measure.ae_ae_of_ae_prod h] with t ht
  have hm : Strichartz.mass volume (fun x => planeRep (c • g) (t,x))=
      ‖c‖^(10/3:ℝ)*Strichartz.mass volume (fun x => planeRep g (t,x)) := by
    unfold Strichartz.mass
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ht] with x hx
    rw [hx,norm_mul,Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  have hn : 0 ≤ Strichartz.mass volume (fun x => planeRep g (t,x)) := integral_nonneg fun _ => by positivity
  unfold density
  rw [hm,Real.mul_rpow (Real.rpow_nonneg (norm_nonneg _) _) hn,← Real.rpow_mul (norm_nonneg _)]
  norm_num

theorem density_integrable (g : PlaneH) : Integrable (density g) := by
  by_cases hz : g=0
  · subst g
    have h := density_smul_ae (0:ℂ) (0:PlaneH)
    simp only [zero_smul,norm_zero,zero_pow (by decide : 5≠0),zero_mul] at h
    exact (integrable_zero ℝ ℝ volume).congr h.symm
  have hn : ‖g‖≠0 := norm_ne_zero_iff.mpr hz
  let q : PlaneH := ((‖g‖⁻¹:ℝ):ℂ) • g
  have hq : ‖q‖=1 := by
    dsimp only [q]
    rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ hn]
  have he : (‖g‖:ℂ) • q=g := by
    dsimp only [q]
    rw [smul_smul,← Complex.ofReal_mul,mul_inv_cancel₀ hn,Complex.ofReal_one,one_smul]
  have hi := (density_unit_integrable hq).const_mul (‖(‖g‖:ℂ)‖^5)
  exact (hi.congr (density_smul_ae (‖g‖:ℂ) q).symm).congr (by rw [he])

theorem moment_integral (g : PlaneH) : moment g=(∫ t, density g t)/constant := by
  simp only [moment,density_eq]

theorem intermediate_power_le (z : ℂ) :
    ‖z‖^(10/3:ℝ) ≤ ‖z‖^2+4*‖z‖^2*‖z‖^2 := by
  rcases le_or_gt ‖z‖ 1 with h|h
  · have hh := Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg z) h
      (by norm_num : (0:ℝ)≤2) (by norm_num : (2:ℝ)≤10/3)
    rw [Real.rpow_two] at hh
    nlinarith [sq_nonneg (‖z‖^2)]
  · have hh := Real.rpow_le_rpow_of_exponent_le h.le (by norm_num : (10/3:ℝ)≤4)
    rw [show (4:ℝ)=(↑(4:ℕ):ℝ) by norm_num,Real.rpow_natCast] at hh
    nlinarith [sq_nonneg ‖z‖,sq_nonneg (‖z‖^2)]

theorem spatial_integrable_ae (g : PlaneH) :
    ∀ᵐ t ∂volume, Integrable (fun x => ‖planeRep g (t,x)‖^(10/3:ℝ)) := by
  filter_upwards [(free_planar_fourth g g).1.prod_right_ae] with t ht
  refine ((free_plane_mass g t).1.add ht).mono'
    (((planeRep_measurable g).comp measurable_prodMk_left).norm.pow_const (10/3:ℝ)).aestronglyMeasurable ?_
  exact .of_forall fun x => by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact intermediate_power_le _

end Strichartz.Free.LineScalar
