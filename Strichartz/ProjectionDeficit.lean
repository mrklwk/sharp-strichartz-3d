module

public import Strichartz.DiagonalSpan
import all Strichartz.DiagonalSpan

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! A projection cross term is controlled by the two complementary
deficits. Symmetrization gives the factor one half for planar pairs. -/
noncomputable section
open MeasureTheory Submodule
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free
open ProductL2
set_option maxHeartbeats 1000000

theorem projected_cross_deficit {J : Type} [NormedAddCommGroup J]
    [InnerProductSpace ℂ J] [CompleteSpace J]
    (S : Set J) (x y : J) (hxy : ⟪x,y⟫_ℂ=0) :
    ‖⟪projectOn S x,projectOn S y⟫_ℂ‖^2 ≤
      (‖x‖^2-‖projectOn S x‖^2)*(‖y‖^2-‖projectOn S y‖^2) := by
  let K := (span ℂ S).topologicalClosure
  have hK : K.starProjection (K.starProjection y)=K.starProjection y :=
    starProjection_eq_self_iff.mpr (K.orthogonalProjectionOnto y).property
  have hO : Kᗮ.starProjection (Kᗮ.starProjection y)=Kᗮ.starProjection y :=
    starProjection_eq_self_iff.mpr (Kᗮ.orthogonalProjectionOnto y).property
  have hsum : ⟪K.starProjection x,K.starProjection y⟫_ℂ+
      ⟪Kᗮ.starProjection x,Kᗮ.starProjection y⟫_ℂ=0 := by
    rw [K.inner_starProjection_left_eq_right,
      Kᗮ.inner_starProjection_left_eq_right]
    rw [hK,hO]
    rw [← inner_add_right,K.starProjection_add_starProjection_orthogonal,hxy]
  have he : ⟪Kᗮ.starProjection x,Kᗮ.starProjection y⟫_ℂ=
      -⟪K.starProjection x,K.starProjection y⟫_ℂ := by
    linear_combination hsum
  have hx := norm_sq_eq_add_norm_sq_starProjection x K
  have hy := norm_sq_eq_add_norm_sq_starProjection y K
  have h := pow_le_pow_left₀ (norm_nonneg ⟪Kᗮ.starProjection x,Kᗮ.starProjection y⟫_ℂ)
    (norm_inner_le_norm (𝕜:=ℂ) (Kᗮ.starProjection x) (Kᗮ.starProjection y)) 2
  rw [he,norm_neg,mul_pow] at h
  change ‖⟪K.starProjection x,K.starProjection y⟫_ℂ‖^2 ≤ _
  change ‖⟪K.starProjection x,K.starProjection y⟫_ℂ‖^2 ≤
    (‖x‖^2-‖K.starProjection x‖^2)*(‖y‖^2-‖K.starProjection y‖^2)
  rw [show ‖x‖^2-‖K.starProjection x‖^2=‖Kᗮ.starProjection x‖^2 by linarith only [hx],
    show ‖y‖^2-‖K.starProjection y‖^2=‖Kᗮ.starProjection y‖^2 by linarith only [hy]]
  exact h

def symmetricPair (g p : PlaneH) : PairH :=
  (1/2:ℂ) • (tensor g p+tensor p g)

theorem pairProj_comm (S : Set PlaneH) (g p : PlaneH) :
    pairProj S g p=pairProj S p g := by
  apply projectOn_eq
  rintro z ⟨v,hv,rfl⟩
  rw [inner_tensor,inner_tensor,mul_comm]

theorem symmetricPair_project (S : Set PlaneH) (g p : PlaneH) :
    projectOn (pairSet S) (symmetricPair g p)=pairProj S g p := by
  simp only [symmetricPair,map_smul,map_add]
  change (1/2:ℂ) • (pairProj S g p+pairProj S p g)=pairProj S g p
  rw [← pairProj_comm]
  module

theorem symmetricPair_orthogonal {g p : PlaneH} (hp : ⟪g,p⟫_ℂ=0) :
    ⟪tensor g g,symmetricPair g p⟫_ℂ=0 := by
  simp only [symmetricPair,inner_smul_right,inner_add_right,inner_tensor,hp,
    mul_zero,zero_mul,add_zero]

theorem symmetricPair_norm {g p : PlaneH} (hg : ‖g‖=1) (hp : ⟪g,p⟫_ℂ=0) :
    ‖symmetricPair g p‖^2=‖p‖^2/2 := by
  have h : ⟪tensor g p,tensor p g⟫_ℂ=0 := by
    rw [inner_tensor,hp,zero_mul]
  have hn : ‖tensor g p+tensor p g‖^2=‖tensor g p‖^2+‖tensor p g‖^2 := by
    simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h
  rw [symmetricPair,norm_smul,mul_pow,hn,norm_tensor,norm_tensor,hg]
  norm_num
  ring

theorem pair_projected_cross {g p : PlaneH} (S : Set PlaneH)
    (hg : ‖g‖=1) (hp : ⟪g,p⟫_ℂ=0) :
    ‖⟪pairProj S g g,pairProj S g p⟫_ℂ‖^2 ≤
      (1-‖pairProj S g g‖^2)*(‖p‖^2/2-‖pairProj S g p‖^2) := by
  have h := projected_cross_deficit (pairSet S) (tensor g g) (symmetricPair g p)
    (symmetricPair_orthogonal hp)
  rwa [symmetricPair_project,symmetricPair_norm hg hp,norm_tensor,hg,one_mul,one_pow] at h

theorem pair_projected_half {g p : PlaneH} (S : Set PlaneH)
    (hg : ‖g‖=1) (hp : ⟪g,p⟫_ℂ=0) :
    ‖pairProj S g p‖^2 ≤ ‖p‖^2/2 := by
  have h := pow_le_pow_left₀ (norm_nonneg (projectOn (pairSet S) (symmetricPair g p)))
    (projectOn_bound (pairSet S) (symmetricPair g p)) 2
  rwa [symmetricPair_project,symmetricPair_norm hg hp] at h

end Strichartz.Free
