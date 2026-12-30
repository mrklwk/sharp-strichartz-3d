module

public import Strichartz.RotateBasic
import all Strichartz.RotateBasic
public import Strichartz.FreeGaussian
import all Strichartz.FreeGaussian

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # The free evolution commutes with orthogonal changes of variables

First use the integral formula for the inverse Fourier transform on a
dense subspace. Both sides are continuous in the input in L².
-/
noncomputable section
open MeasureTheory
open scoped FourierTransform SchwartzMap
namespace Strichartz.Free

theorem rotate_congr (A : Rotation) {f : H} {v : R3 → ℂ} (he : ⇑f =ᵐ[volume] v) :
    ⇑(rotate A f) =ᵐ[volume] (v ∘ A) := by
  refine (rotate_ae A f).trans ?_
  exact A.measurePreserving.quasiMeasurePreserving.ae he

theorem inverse_rotate (A : Rotation) (f : H) :
    fourier.symm (rotate A f) = rotate A (fourier.symm f) := by
  have d := SchwartzMap.denseRange_toLpCLM (E := R3) (F := ℂ) (μ := volume)
    (p := 2) (by norm_num)
  refine d.induction_on (p := fun g => fourier.symm (rotate A g) = rotate A (fourier.symm g)) f
    (isClosed_eq (fourier.symm.continuous.comp (rotate_continuous A))
      ((rotate_continuous A).comp fourier.symm.continuous)) ?_
  intro φ
  rw [SchwartzMap.toLpCLM_apply]
  have he := φ.coeFn_toLp (by norm_num : (2:ENNReal) ≠ 0) volume
  apply Lp.ext
  refine (inverse_fourier_ae _ (rotate_congr A he)
    (A.measurePreserving.integrable_comp_of_integrable φ.integrable)).trans ?_
  refine Filter.EventuallyEq.trans ?_ (rotate_congr A (inverse_fourier_ae _ he φ.integrable)).symm
  exact Filter.Eventually.of_forall (Real.fourierInv_comp_linearIsometry A φ)

theorem fourier_rotate (A : Rotation) (f : H) :
    fourier (rotate A f) = rotate A (fourier f) := by
  apply fourier.symm.injective
  rw [inverse_rotate,fourier.symm_apply_apply,fourier.symm_apply_apply]

theorem mult_rotate (A : Rotation) (t : ℝ) (f : H) :
    mult t (rotate A f) = rotate A (mult t f) := by
  apply Lp.ext
  filter_upwards [mult_ae t (rotate A f),rotate_ae A f,rotate_congr A (mult_ae t f)]
    with x h k l
  simp only [h,k,l,Function.comp_apply,phase,A.norm_map]

theorem flow_rotate (A : Rotation) (t : ℝ) (f : H) :
    flow t (rotate A f) = rotate A (flow t f) := by
  rw [flow,fourier_rotate,mult_rotate,inverse_rotate]
  rfl

end Strichartz.Free
