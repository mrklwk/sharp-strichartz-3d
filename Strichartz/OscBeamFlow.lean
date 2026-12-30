module

public import Strichartz.CubePlane
import all Strichartz.CubePlane
public import Strichartz.BasisCutoff
import all Strichartz.BasisCutoff

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The center/difference change of variables commutes with simultaneous
free evolution. Pass to the Euclidean plane to use Fourier covariance
under orthogonal maps. -/
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace FourierTransform SchwartzMap
namespace Strichartz.Free.Gauss.Signed.Coordinates
open ProductL2 Line.Fock

private def rotation : Plane₂ ≃ₗᵢ[ℝ] Plane₂ := frameLin.toLinearIsometryEquiv rfl

private def turn : PlaneH →ₗᵢ[ℂ] PlaneH :=
  Lp.compMeasurePreservingₗᵢ ℂ _ rotation.measurePreserving

private theorem turn_ae (f : PlaneH) : ∀ᵐ x : Plane₂, turn f x = f (rotation x) :=
  Lp.coeFn_compMeasurePreserving f rotation.measurePreserving

private theorem turn_join (f : Row.K) : turn (Cube.joinL2 f) = Cube.joinL2 (beam f) := by
  apply Lp.ext
  filter_upwards [turn_ae (Cube.joinL2 f),Cube.joinL2_ae (beam f),
    rotation.measurePreserving.quasiMeasurePreserving.ae (Cube.joinL2_ae f),
    Cube.split_preserving.quasiMeasurePreserving.ae (beam_ae f)] with x h₁ h₂ h₃ h₄
  exact (h₁.trans h₃).trans (h₂.trans h₄).symm

private theorem turn_congr {f : PlaneH} {g : Plane₂ → ℂ} (h : ⇑f =ᵐ[volume] g) :
    ⇑(turn f) =ᵐ[volume] g ∘ rotation :=
  EventuallyEq.trans (turn_ae f) (rotation.measurePreserving.quasiMeasurePreserving.ae h)

private theorem turn_fourier (f : PlaneH) :
    DimFlow.fourier Plane₂ (turn f) = turn (DimFlow.fourier Plane₂ f) := by
  have hd := SchwartzMap.denseRange_toLpCLM (E := Plane₂) (F := ℂ) (μ := volume)
    (p := 2) (by norm_num)
  refine hd.induction_on (p := fun g =>
    DimFlow.fourier Plane₂ (turn g) = turn (DimFlow.fourier Plane₂ g)) f
    (isClosed_eq ((DimFlow.fourier Plane₂).continuous.comp turn.continuous)
      (turn.continuous.comp (DimFlow.fourier Plane₂).continuous)) ?_
  intro φ
  rw [SchwartzMap.toLpCLM_apply]
  have he := φ.coeFn_toLp (by norm_num : (2:ENNReal) ≠ 0) volume
  apply Lp.ext
  refine (Cube.forward_fourier_ae _ (turn_congr he)
    (rotation.measurePreserving.integrable_comp_of_integrable φ.integrable)).trans ?_
  refine EventuallyEq.trans ?_ (turn_congr (Cube.forward_fourier_ae _ he φ.integrable)).symm
  exact Eventually.of_forall (Real.fourier_comp_linearIsometry rotation φ)

private theorem turn_mult (t : ℝ) (f : PlaneH) :
    DimFlow.mult t (turn f) = turn (DimFlow.mult t f) := by
  apply Lp.ext
  filter_upwards [DimFlow.mult_ae t (turn f),turn_ae f,
    turn_congr (DimFlow.mult_ae t f)] with x h₁ h₂ h₃
  simp only [h₁,h₂,h₃,Function.comp_apply,DimFlow.phase,rotation.norm_map]

private theorem turn_flow (t : ℝ) (f : PlaneH) :
    planeFlow t (turn f) = turn (planeFlow t f) := by
  apply (DimFlow.fourier Plane₂).injective
  rw [turn_fourier,planeFlow,planeFlow,DimFlow.flow,DimFlow.flow,
    LinearIsometryEquiv.apply_symm_apply,LinearIsometryEquiv.apply_symm_apply,
    turn_fourier,turn_mult]

def beamFlow (t : ℝ) : Row.K →ₗ[ℂ] Row.K where
  toFun f := Cube.joinL2.symm (planeFlow t (Cube.joinL2 f))
  map_add' x y := by
    have hh := DimFlow.flow_linear t 1 1 (Cube.joinL2 x) (Cube.joinL2 y)
    simp only [one_smul] at hh
    rw [map_add,planeFlow,hh,map_add]
    rfl
  map_smul' c x := by
    have hh := DimFlow.flow_linear t c 0 (Cube.joinL2 x) (Cube.joinL2 x)
    simp only [zero_smul,add_zero] at hh
    rw [map_smul,planeFlow,hh,map_smul]
    rfl

theorem beamFlow_tensor (t : ℝ) (u v : LineH) :
    beamFlow t (tensor u v) = tensor (lineFlow t u) (lineFlow t v) := by
  apply Cube.joinL2.injective
  change Cube.joinL2 (Cube.joinL2.symm (planeFlow t (Cube.separatedInput u v))) = _
  rw [LinearIsometryEquiv.apply_symm_apply,Cube.flow_factor]
  rfl

theorem beamFlow_turn (t : ℝ) (f : Row.K) : beamFlow t (beam f) = beam (beamFlow t f) := by
  apply Cube.joinL2.injective
  change Cube.joinL2 (Cube.joinL2.symm (planeFlow t (Cube.joinL2 (beam f)))) =
    Cube.joinL2 (beam (Cube.joinL2.symm (planeFlow t (Cube.joinL2 f))))
  rw [LinearIsometryEquiv.apply_symm_apply,← turn_join,← turn_join,
    LinearIsometryEquiv.apply_symm_apply,turn_flow]

end Strichartz.Free.Gauss.Signed.Coordinates
