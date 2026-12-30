module

public import Strichartz.SwapCircleLaw
import all Strichartz.SwapCircleLaw
public import Strichartz.StabilityPair
import all Strichartz.StabilityPair

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Each reflection of the relative coordinate is self-adjoint.
A family of reflected copies of a fixed vector can therefore have a
nonconstant angular phase only if it is orthogonal to the original.
Averaging the reflection coefficients identifies the collision projection. -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Stability.Hermite
open Lens

theorem reflect_twice (θ : ℝ) (x : Plane₂ × Plane₂) :
    circleReflect θ (circleReflect θ x) = x := by
  have hd : ⟪(circleReflect θ x).1 - (circleReflect θ x).2,circleDir θ⟫_ℝ =
      -⟪x.1-x.2,circleDir θ⟫_ℝ := by
    simp only [circleReflect,inner_sub_left,inner_add_left,real_inner_smul_left,
      real_inner_self_eq_norm_sq,circleDir_norm]
    ring
  rw [circleReflect,hd]
  apply Prod.ext <;> simp only [circleReflect,neg_smul] <;> abel

theorem twist_twice (θ : ℝ) (F : PairH) : circleTwist θ (circleTwist θ F) = F := by
  apply Lp.ext
  filter_upwards [circleTwist_ae θ (circleTwist θ F),
    (circleReflect_preserving θ).quasiMeasurePreserving.ae (circleTwist_ae θ F)] with x hx hy
  rw [hx,hy,reflect_twice]

theorem twist_inner (θ : ℝ) (F G : PairH) :
    ⟪circleTwist θ F,G⟫_ℂ = ⟪F,circleTwist θ G⟫_ℂ := by
  have h : ⟪circleTwist θ F,circleTwist θ (circleTwist θ G)⟫_ℂ =
      ⟪F,circleTwist θ G⟫_ℂ :=
    (Lp.compMeasurePreservingₗᵢ ℂ _ (circleReflect_preserving θ)).inner_map_map F (circleTwist θ G)
  rwa [twist_twice] at h

theorem twist_real (θ : ℝ) (F : PairH) : (⟪F,circleTwist θ F⟫_ℂ).im = 0 :=
  Complex.conj_eq_iff_im.mp ((inner_conj_symm (circleTwist θ F) F).trans (twist_inner θ F F))

theorem action_of_twist {F : PairH} {m n : ℕ}
    (h : ∀ θ, ⟪F,circleTwist θ F⟫_ℂ = if m=n then ⟪F,F⟫_ℂ else 0) :
    Q F = if m=n then 0 else F := by
  let K := Collision.sub (gaussianPair Plane₂)
  have he : (∫ θ, ⟪F,circleTwist θ F⟫_ℂ ∂angle) =
      ⟪K.starProjection F,K.starProjection F⟫_ℂ :=
    circle_pair_averaged (gaussianPair_family Plane₂) F F
  simp only [h,integral_const,probReal_univ,one_smul] at he
  by_cases hmn : m=n
  · rw [if_pos hmn]
    rw [if_pos hmn] at he
    have hn : ‖F‖^2 = ‖K.starProjection F‖^2 := by
      rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),
        InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),he]
    have hp : ‖F‖^2 = ‖K.starProjection F‖^2 + ‖Q F‖^2 :=
      Submodule.norm_sq_eq_add_norm_sq_starProjection F K
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith only [hp,hn]))
  · rw [if_neg hmn]
    rw [if_neg hmn] at he
    have hz : K.starProjection F = 0 := inner_self_eq_zero.mp he.symm
    change Kᗮ.starProjection F = F
    rw [Submodule.starProjection_orthogonal_val,hz,sub_zero]

private theorem phase_eq (θ : ℝ) (m n : ℕ) :
    (-Complex.exp (2*(θ:ℂ)*Complex.I))^m * (-Complex.exp (-(2*(θ:ℂ))*Complex.I))^n =
      Complex.exp (2*(θ:ℂ)*((m:ℂ)-n)*Complex.I) * (-1:ℂ)^(m+n) := by
  rw [neg_pow (Complex.exp _),neg_pow (Complex.exp _),← Complex.exp_natCast_mul,← Complex.exp_natCast_mul,mul_mul_mul_comm,
    ← Complex.exp_add,← pow_add,mul_comm]
  congr 2
  ring

private theorem phase_real {c : ℂ} {m n : ℕ} (hne : m ≠ n)
    (h : ∀ θ : ℝ, (Complex.exp (2*(θ:ℂ)*((m:ℂ)-n)*Complex.I) * c).im = 0) : c = 0 := by
  have hd : (m:ℂ) - n ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
  have he : 2 * (↑(π / (4 * ((m:ℝ) - n))) : ℂ) * ((m:ℂ)-n) = (π:ℂ)/2 := by
    push_cast
    field_simp
    ring
  have hh := h (π / (4 * ((m:ℝ) - n)))
  rw [he,Complex.exp_pi_div_two_mul_I,Complex.I_mul_im] at hh
  exact Complex.ext hh (by simpa using h 0)

theorem q_of_twist (F J : PairH) (m n : ℕ) (he : m=n → J=F)
    (h : ∀ θ : ℝ, circleTwist θ F =
      ((-Complex.exp (2*(θ:ℂ)*Complex.I))^m *
       (-Complex.exp (-(2*(θ:ℂ))*Complex.I))^n) • J) :
    Q F = if m=n then 0 else F := by
  have hi (θ : ℝ) : ⟪F,circleTwist θ F⟫_ℂ =
      Complex.exp (2*(θ:ℂ)*((m:ℂ)-n)*Complex.I) * ((-1:ℂ)^(m+n) * ⟪F,J⟫_ℂ) := by
    rw [h,inner_smul_right,phase_eq,mul_assoc]
  apply action_of_twist
  intro θ
  rw [hi]
  split
  · rename_i hmn
    rw [he hmn,hmn,← two_mul,pow_mul]
    norm_num
  · rename_i hne
    have hc : (-1:ℂ)^(m+n) * ⟪F,J⟫_ℂ = 0 :=
      phase_real hne fun u => by rw [← hi,twist_real]
    rw [hc,mul_zero]

end Strichartz.Free.Stability.Hermite
