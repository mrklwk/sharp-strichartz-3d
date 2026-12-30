module

public import Strichartz.GroundRatioDensity29
import all Strichartz.GroundRatioDensity29

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The source higher moment is exactly the actual planar mixed moment.
Its21/20 bound follows from the proved planar L4 interpolation estimate. -/
noncomputable section
open MeasureTheory Real
namespace Strichartz.LineVariation.GaussianRatio
open Free Free.Gauss Free.Gauss.Line.Fock.Basis Lens
set_option maxHeartbeats 1200000

theorem time_scale_cancel {r : ℝ} (hr : 0<r) :
    constant*(2*r^2/π)*(ratioScale r)^(3/2:ℝ)=1 := by
  have hu : 0<r^2/π := by positivity
  have hp : (3/5:ℝ)^(3/2:ℝ)*(5/3:ℝ)^(3/2:ℝ)=1 := by
    rw [←Real.mul_rpow (by norm_num : (0:ℝ)≤3/5) (by norm_num : (0:ℝ)≤5/3)]
    norm_num
  rw [ratioScale,Real.mul_rpow (by norm_num : (0:ℝ)≤5/3) (Real.rpow_nonneg hu.le _),
    ←Real.rpow_mul hu.le]
  norm_num only [show (-2/3:ℝ)*(3/2)=-1 by norm_num,Real.rpow_neg_one]
  rw [constant]
  calc
    _ = ((3/5:ℝ)^(3/2:ℝ)*(5/3:ℝ)^(3/2:ℝ))*((r^2/π)*(r^2/π)⁻¹) := by ring
    _ = 1 := by rw [hp,mul_inv_cancel₀ hu.ne',mul_one]

theorem source_higher_density {a : ℂ} (ha : 0<a.re) (c d : ℂ) (g : PlaneH) (t : ℝ) :
    OscTime.μ a t*(∫ x,‖sourceRatio ha c d g (t,x)‖^(10/3:ℝ) ∂spatialLaw)^(3/2:ℝ)=
      Free.LineScalar.density g t/constant := by
  have hm : 0≤∫ x : Space,‖planeRep g (t,x)‖^(10/3:ℝ) := integral_nonneg fun _ => by positivity
  rw [source_higher_spatial,Real.mul_rpow (ratio_scale_pos (nu_pos ha t)).le hm]
  have he := time_scale_cancel (nu_pos ha t)
  rw [←gaussian_time_scale ha t] at he
  unfold Free.LineScalar.density Strichartz.mass
  field_simp [constant_pos.ne']
  linear_combination (∫ x : Space,‖planeRep g (t,x)‖^(10/3:ℝ))^(3/2:ℝ)*he

theorem source_higher_moment {a : ℂ} (ha : 0<a.re) (c d : ℂ) (g : PlaneH) :
    (∫ t,(∫ x,‖sourceRatio ha c d g (t,x)‖^(10/3:ℝ) ∂spatialLaw)^(3/2:ℝ) ∂timeLaw ha)=
      Free.LineScalar.moment g := by
  rw [time_integral]
  simp_rw [source_higher_density]
  rw [integral_div,Free.LineScalar.moment_integral]

theorem source_higher_bound {a : ℂ} (ha : 0<a.re) (c d : ℂ) (g : PlaneH) (hg : ‖g‖=1) :
    (∫ t,(∫ x,‖sourceRatio ha c d g (t,x)‖^(10/3:ℝ) ∂spatialLaw)^(3/2:ℝ) ∂timeLaw ha)^(2/3:ℝ)<21/20 := by
  rw [source_higher_moment]
  exact Free.LineScalar.moment_higher_ceiling hg

end Strichartz.LineVariation.GaussianRatio

namespace Strichartz.Free.Decomposition
open Gauss LineVariation.GaussianRatio

theorem direction_source_higher {F : H} {ι : Type} (d : Decomposition F ι)
    {a : ℂ} {p : LineH} (hp : d.BestLine a p) (hu : 0<d.miss p) (c e : ℂ) :
    (∫ t,(∫ x,‖sourceRatio hp.1.2.1 c e (d.planeDirection p) (t,x)‖^(10/3:ℝ)
      ∂spatialLaw)^(3/2:ℝ) ∂timeLaw hp.1.2.1)^(2/3:ℝ)<21/20 :=
  source_higher_bound hp.1.2.1 c e _ (d.direction_unit hp hu)

end Strichartz.Free.Decomposition
