module

public import Strichartz.FactorFlowLens
import all Strichartz.FactorFlowLens

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Unitary norm and orthogonality identities in oscillator coordinates
The isometries at a fixed angle work for all inputs simultaneously.
-/
noncomputable section
open MeasureTheory Real
namespace Strichartz.Free
open Lens

set_option maxHeartbeats 400000 in
theorem first_isometry {θ : ℝ} (hθ : θ ∈ window) :
    ∃ L : H →ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure Lens.Space),
      ∀ f, ⇑(L f) =ᵐ[volume] Lens.first (U f) θ := by
  letI := Lens.haar
  have hc := cos_pos_of_mem_Ioo hθ
  let T : H →ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure Lens.Space) :=
    (Lp.compMeasurePreservingₗᵢ ℂ _ coord_volume).comp
      (DimFlow.evolve (time θ)).toLinearIsometry
  have he (f : H) : ⇑(T f) =ᵐ[volume] fun x => U f (time θ,x) :=
    (Lp.coeFn_compMeasurePreserving (flow (time θ) f) coord_volume).trans
      (U_slice (time θ) f).symm
  let p := fun x : Lens.Space => Complex.exp (↑((3*θ-radiusSq x*tan θ)/2:ℝ) * Complex.I) *
    (↑(((cos θ)^(3/2:ℝ))⁻¹):ℂ)
  refine Dilate.lift T _ he (inv_pos.mpr hc).ne' (p := p) (by unfold p radiusSq; fun_prop) ?_
  intro x
  unfold p
  rw [norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
    ← abs_pow,inv_pow,← Real.rpow_mul_natCast hc.le,Lens.rank,inv_pow]
  norm_num

theorem compactify_isometry :
    ∀ᵐ θ ∂angle, ∃ L : H →ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure Lens.Space),
      ∀ f, ⇑(L f) =ᵐ[volume] fun x => compactify U f (θ,x) := by
  letI := Lens.haar
  filter_upwards [angle_windows] with θ h
  by_cases ht : θ ∈ window
  · simpa only [compactify,Lens.inverse,if_pos ht] using first_isometry ht
  · simpa only [compactify,Lens.inverse,if_neg ht] using
      Dilate.reflect (fun f => Lens.first (U f) (θ-π)) (first_isometry (h.resolve_left ht))

end Strichartz.Free
