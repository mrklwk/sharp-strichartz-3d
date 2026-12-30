module

public import Strichartz.OscProduct
import all Strichartz.OscProduct
public import Strichartz.OscMixed
import all Strichartz.OscMixed
public import Strichartz.SmoothPlaneCut
import all Strichartz.SmoothPlaneCut

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The weighted planar Gram operator for the mixed integral. -/
noncomputable section
open MeasureTheory Real
open scoped ComplexConjugate InnerProductSpace
namespace Strichartz.Free.Gauss.Signed.Coordinates
open Line.Fock.Basis OscTime Lens

variable {a : ℂ} {p : PlaneH} {hp : Width a p} (w : Coordinates hp)

def damping (t : ℝ) : Smooth.Weight Plane₂ where
  val X := Mixed.attenuation a w.c t X.ofLp.1 * Mixed.attenuation a w.d t X.ofLp.2
  meas := by
    have hm := WithLp.measurable_ofLp 2 Plane
    unfold Mixed.attenuation
    fun_prop
  bound X := by
    have h (c : ℂ) (s : ℝ) : Mixed.attenuation a c t s ≤ 1 := by
      rw [Mixed.attenuation,Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _)
    have hn (c : ℂ) (s : ℝ) : 0 ≤ Mixed.attenuation a c t s := (Real.exp_pos _).le
    rw [abs_of_nonneg (mul_nonneg (hn _ _) (hn _ _))]
    exact mul_le_one₀ (h _ _) (hn _ _) (h _ _)

def panel (t : ℝ) (X : Plane) :=
  307/200 * Mixed.attenuation a w.c t X.1 * Mixed.attenuation a w.d t X.2

def planar (t : ℝ) : PlaneH →L[ℂ] PlaneH :=
  let E : PlaneH →L[ℂ] PlaneH := (DimFlow.evolve t).toContinuousLinearEquiv.toContinuousLinearMap
  (307/200:ℂ) • (E.adjoint.comp (((w.damping t).act volume).comp E))

def planePair (t : ℝ) (f g : PlaneH) (X : Plane) :=
  (w.panel t X:ℂ) * (conj (planeFlow t f (WithLp.toLp 2 X)) * planeFlow t g (WithLp.toLp 2 X))

theorem plane_gram (t : ℝ) (f g : PlaneH) :
    Integrable (w.planePair t f g) ∧
      (∫ X, w.planePair t f g X) = ⟪f,w.planar t g⟫_ℂ := by
  let F := planeFlow t f
  let G := (w.damping t).act volume (planeFlow t g)
  let P := fun X : Plane₂ => ⟪F X,G X⟫_ℂ
  have hi : Integrable P := L2.integrable_inner F G
  have he : (fun X : Plane => (307/200:ℂ)*P (WithLp.toLp 2 X)) =ᵐ[volume] w.planePair t f g := by
    filter_upwards [plane_coord_preserving.quasiMeasurePreserving.ae
      ((w.damping t).act_ae (planeFlow t g))] with X h
    change (307/200:ℂ)*⟪planeFlow t f (WithLp.toLp 2 X),G (WithLp.toLp 2 X)⟫_ℂ = _
    rw [RCLike.inner_apply',show G _ = _ from h]
    simp only [damping,planePair,panel]
    push_cast
    ring
  refine ⟨((plane_coord_preserving.integrable_comp_of_integrable hi).const_mul
    (307/200:ℂ)).congr he,?_⟩
  have hint : (∫ X, P (WithLp.toLp 2 X)) = ⟪F,G⟫_ℂ := by
    rw [L2.inner_def]
    change _ = ∫ X, P X
    exact (integral_map plane_coord_preserving.aemeasurable
      (show AEStronglyMeasurable P (Measure.map (WithLp.toLp 2) volume) by
        rw [plane_coord_preserving.map_eq]; exact hi.1)).symm.trans
          (by rw [plane_coord_preserving.map_eq])
  erw [integral_congr_ae he.symm,integral_const_mul,hint]
  rw [planar,_root_.smul_apply,inner_smul_right,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right]
  rfl

theorem planar_pulse (t : ℝ) (x y u v : ℂ) :
    ⟪w.pulse x y,w.planar t (w.pulse u v)⟫_ℂ =
      Complex.exp ((1-(Projection.Schur.q:ℂ))*(conj (minus x y)*minus u v +
        conj (plus x y)*plus u v) - (Projection.Schur.q:ℂ)*conj (ρ a t)*
        conj (minus x y)*conj (plus x y) - (Projection.Schur.q:ℂ)*ρ a t*minus u v*plus u v) := by
  rw [← (w.plane_gram _ _ _).2]
  unfold planePair panel
  have hi := Mixed.plane_integral w t x y u v
  refine hi.trans ?_
  apply congrArg Complex.exp
  rw [circular_inner,
    mul_assoc _ (conj (minus x y)),← map_mul,circular_square,
    mul_assoc _ (minus u v),circular_square]
  simp only [Mixed.axis,map_div₀,map_add,map_pow,map_ofNat]
  ring

end Strichartz.Free.Gauss.Signed.Coordinates
