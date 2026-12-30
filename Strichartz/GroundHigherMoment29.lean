module

public import Strichartz.PlanarMixedFinite
import all Strichartz.PlanarMixedFinite
public import Strichartz.ProjectFactorNorm
import all Strichartz.ProjectFactorNorm
public import Strichartz.LineCurve
import all Strichartz.LineCurve

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The exact nonsharp planar interpolation bound closes the higher
mixed-moment numerical budget without finite matrix certificates. -/
noncomputable section
open MeasureTheory Real
namespace Strichartz.Free.LineScalar
open Lens Variational Extract
set_option maxHeartbeats 1200000

theorem density_unit_ceiling {g : PlaneH} (hg : ‖g‖=1) :
    (∫ t, density g t)≤(1/4:ℝ)*(1-Stability.D g) := by
  obtain ⟨hi,he⟩ := plane_moment g hg
  erw [←he,integral_prod _ hi,←integral_const_mul]
  apply integral_mono_of_nonneg (.of_forall fun _ => by unfold density Strichartz.mass; positivity)
    (hi.integral_prod_left.const_mul _)
  filter_upwards [hi.prod_right_ae] with t ht
  obtain ⟨h₁,h₂⟩ := plane_unit hg t
  let m := Strichartz.mass volume (fun x => planeRep g (t,x))
  have hm : 0≤m := integral_nonneg fun _ => by positivity
  have hh := young_slice (sqrt_nonneg m) h₁ h₂ ht
  have hx : m*√m=(√m)^3 := by rw [pow_succ,Real.sq_sqrt hm]
  rw [density_eq]
  change (√m)^3≤_
  change 3*(m*√m)≤_ at hh
  rw [hx] at hh
  linarith only [hh]

theorem moment_square_ceiling {g : PlaneH} (hg : ‖g‖=1) :
    (moment g)^2≤125/108 := by
  have hI : (∫ t,density g t)≤(1/4:ℝ) :=
    (density_unit_ceiling hg).trans (by linarith only [Stability.D_nonneg g])
  have hI0 : 0≤∫ t,density g t := integral_nonneg fun _ => by unfold density Strichartz.mass; positivity
  have hsq : (∫ t,density g t)^2≤(1/4:ℝ)^2 := pow_le_pow_left₀ hI0 hI 2
  rw [moment_integral,div_pow,div_le_iff₀ (sq_pos_of_pos constant_pos),Gauss.Line.constant_square]
  norm_num at hsq ⊢
  exact hsq

theorem height_exact_ceiling {g : PlaneH} (hg : ‖g‖=1) : height g<21/20 := by
  have hcube : (height g)^3<(21/20:ℝ)^3 := by
    rw [height_cube]
    exact (moment_square_ceiling hg).trans_lt (by norm_num)
  nlinarith [sq_nonneg (height g-21/20)]

theorem moment_higher_ceiling {g : PlaneH} (hg : ‖g‖=1) :
    (moment g)^(2/3:ℝ)<21/20 := by
  have he : height g=(moment g)^(2/3:ℝ) := by
    unfold height
    rw [←Real.rpow_natCast (moment g) 2,←Real.rpow_mul (moment_nonneg g)]
    norm_num
  rw [←he]
  exact height_exact_ceiling hg

theorem integral_higher_ceiling {g : PlaneH} (hg : ‖g‖=1) :
    ((∫ t : ℝ,(∫ x : Lens.Plane,‖planeRep g (t,x)‖^(10/3:ℝ))^(3/2:ℝ))/constant)^(2/3:ℝ)<21/20 := by
  simpa only [moment_integral,density,Strichartz.mass] using moment_higher_ceiling hg

end Strichartz.Free.LineScalar

namespace Strichartz.Free.Decomposition
open Gauss LineScalar

theorem direction_higher_moment {F : H} {ι : Type} (d : Decomposition F ι)
    {a : ℂ} {p : LineH} (hp : d.BestLine a p) (hu : 0<d.miss p) :
    (LineScalar.moment (d.planeDirection p))^(2/3:ℝ)<21/20 :=
  moment_higher_ceiling (d.direction_unit hp hu)

end Strichartz.Free.Decomposition
