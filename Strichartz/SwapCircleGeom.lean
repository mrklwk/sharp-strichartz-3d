module

public import Strichartz.RotateBasic
import all Strichartz.RotateBasic

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Orthogonal changes of coordinates for the perpendicular circle

The line goes to the planar direction (cos θ, sin θ). Exchanging two
line coordinates prior to this change of variables reflects the relative
planar displacement and leaves the two new line coordinates fixed.
-/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace
namespace Strichartz.Free

def circleDir (θ : ℝ) : Plane₂ := WithLp.toLp 2 (cos θ, sin θ)

theorem circleDir_norm (θ : ℝ) : ‖circleDir θ‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [WithLp.prod_norm_sq_eq_of_L2]
  simpa only [circleDir,WithLp.toLp_fst,WithLp.toLp_snd,Real.norm_eq_abs,sq_abs,one_pow]
    using cos_sq_add_sin_sq θ

def circleMix (θ a b : ℝ) : Plane₂ :=
  WithLp.toLp 2 (-sin θ * a + cos θ * b,cos θ * a + sin θ * b)

theorem circleMix_norm (θ a b : ℝ) : ‖circleMix θ a b‖^2 = a^2+b^2 := by
  simp only [WithLp.prod_norm_sq_eq_of_L2,circleMix,WithLp.toLp_fst,WithLp.toLp_snd,
    Real.norm_eq_abs,sq_abs]
  linarith only [congrArg (fun u : ℝ => u*(a^2+b^2)) (sin_sq_add_cos_sq θ)]

theorem circleMix_dot (θ a b : ℝ) : ⟪circleMix θ a b,circleDir θ⟫_ℝ = b := by
  change cos θ * (-sin θ * a + cos θ * b) + sin θ * (cos θ * a + sin θ * b) = b
  linarith only [congrArg (fun u : ℝ => u*b) (sin_sq_add_cos_sq θ)]

theorem circleMix_shift (θ a b t : ℝ) :
    circleMix θ a b + t • circleDir θ = circleMix θ a (b+t) := by
  apply WithLp.ofLp_injective 2
  apply Prod.ext <;> simp [circleMix,circleDir] <;> ring

def circleRotLin (θ : ℝ) : R3 →ₗᵢ[ℝ] R3 where
  toFun x := WithLp.toLp 2 (circleMix θ x.fst.fst x.snd,x.fst.snd)
  map_add' x y := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · apply WithLp.ofLp_injective 2
      apply Prod.ext <;> simp [circleMix] <;> ring
    · rfl
  map_smul' c x := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · apply WithLp.ofLp_injective 2
      apply Prod.ext <;> simp [circleMix] <;> ring
    · rfl
  norm_map' x := by
    change ‖WithLp.toLp 2 (circleMix θ x.fst.fst x.snd, x.fst.snd)‖ = ‖x‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [WithLp.prod_norm_sq_eq_of_L2,WithLp.prod_norm_sq_eq_of_L2 x,
      WithLp.prod_norm_sq_eq_of_L2 x.fst]
    simp only [WithLp.toLp_fst,WithLp.toLp_snd,circleMix_norm,Real.norm_eq_abs,sq_abs]
    ring

def circleRotation (θ : ℝ) : Rotation := (circleRotLin θ).toLinearIsometryEquiv rfl

theorem circleRotation_apply (θ : ℝ) (x : R3) :
    circleRotation θ x = WithLp.toLp 2 (circleMix θ x.fst.fst x.snd,x.fst.snd) := rfl

theorem continuous_circleRotation : Continuous circleRotation := by
  apply rotation_inducing.continuous_iff.mpr
  apply continuous_clm_apply.mpr
  intro x
  change Continuous (fun θ => circleRotation θ x)
  simp only [circleRotation_apply,circleMix]
  apply (WithLp.prod_continuous_toLp 2 Plane₂ ℝ).comp
  apply Continuous.prodMk _ continuous_const
  apply (WithLp.prod_continuous_toLp 2 ℝ ℝ).comp
  fun_prop

def circleReflect (θ : ℝ) (p : Plane₂ × Plane₂) : Plane₂ × Plane₂ :=
  (p.1 - ⟪p.1-p.2,circleDir θ⟫_ℝ • circleDir θ, p.2 + ⟪p.1-p.2,circleDir θ⟫_ℝ • circleDir θ)

theorem circleReflect_mix (θ a b c d : ℝ) :
    circleReflect θ (circleMix θ a b,circleMix θ c d) =
    (circleMix θ a d,circleMix θ c b) := by
  simp only [circleReflect,inner_sub_left,circleMix_dot]
  simp only [sub_eq_add_neg,← neg_smul,
    circleMix_shift]
  rw [show b + -(b + -d) = d by ring,show d + (b + -d) = b by ring]

theorem circleReflect_norm (θ : ℝ) (x : Plane₂ × Plane₂) :
    ‖(circleReflect θ x).1‖^2 + ‖(circleReflect θ x).2‖^2 = ‖x.1‖^2 + ‖x.2‖^2 := by
  simp only [circleReflect,norm_sub_sq_real,norm_add_sq_real,real_inner_smul_right,
    norm_smul,circleDir_norm,mul_one,Real.norm_eq_abs,sq_abs,inner_sub_left]
  ring

private abbrev TwoPlanes := WithLp 2 (Plane₂ × Plane₂)

private def reflectLin (θ : ℝ) : TwoPlanes →ₗᵢ[ℝ] TwoPlanes where
  toFun x := WithLp.toLp 2 (circleReflect θ x.ofLp)
  map_add' x y := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext <;> simp only [circleReflect,WithLp.ofLp_add,
      Prod.fst_add,Prod.snd_add,add_sub_add_comm,inner_add_left,add_smul]
    abel
  map_smul' c x := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext <;> simp only [circleReflect,WithLp.ofLp_smul,
      Prod.smul_fst,Prod.smul_snd,← smul_sub,real_inner_smul_left,RingHom.id_apply,
      mul_smul,smul_add]
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [WithLp.prod_norm_sq_eq_of_L2,WithLp.prod_norm_sq_eq_of_L2 x]
    exact circleReflect_norm θ x.ofLp

theorem circleReflect_preserving (θ : ℝ) :
    MeasurePreserving (circleReflect θ) ((volume : Measure Plane₂).prod volume)
      (volume.prod volume) := by
  let B := (reflectLin θ).toLinearIsometryEquiv rfl
  rw [← Measure.volume_eq_prod]
  exact (WithLp.volume_preserving_ofLp Plane₂ Plane₂).comp
    (B.measurePreserving.comp (WithLp.volume_preserving_toLp Plane₂ Plane₂))

end Strichartz.Free
