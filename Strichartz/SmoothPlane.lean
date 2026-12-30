module

public import Strichartz.SmoothPlaneProject
import all Strichartz.SmoothPlaneProject
public import Strichartz.SmoothPlaneEquiv
import all Strichartz.SmoothPlaneEquiv
public import Strichartz.MomentumFree
import all Strichartz.MomentumFree
public import Strichartz.SwapCircleLaw
import all Strichartz.SwapCircleLaw
public import Strichartz.UniqueExchange
import all Strichartz.UniqueExchange

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Simultaneous Gaussian smoothing contracts the projected pair norm

The spatial and Fourier families give the same Gram entries, since both
satisfy exactly the same exchange law.
-/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Strichartz.Free.Smooth
open Collision ProductL2

private theorem exists_line : ∃ x : LineH, x ≠ 0 := by
  obtain ⟨v,_,hv⟩ := gaussianChar_exists (0 : Spacetime ℝ)
  refine ⟨v,fun he => ?_⟩
  rw [he] at hv
  obtain ⟨x,hx,h0⟩ := (hv.and (Lp.coeFn_zero ℂ 2 (volume : Measure ℝ))).exists
  rw [h0] at hx
  exact (mul_ne_zero (Complex.ofReal_ne_zero.mpr (collisionWeight_pos _).ne')
    (Complex.exp_ne_zero _)) hx.symm

theorem exchange_pair_congr {S T : Set PlaneH} {A : ℝ → Rotation}
    (hs : ExchangeLaw A S) (ht : ExchangeLaw A T) (p q r s : PlaneH) :
    ⟪pairProj S p q,pairProj S r s⟫_ℂ = ⟪pairProj T p q,pairProj T r s⟫_ℂ := by
  obtain ⟨v,hv⟩ := exists_line
  have hn : ⟪v,v⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr hv
  exact mul_left_cancel₀ (mul_ne_zero hn hn)
    ((hs p q r s v v v v).2.symm.trans (ht p q r s v v v v).2)

theorem pair_generators_eq (p q : PlaneH) :
    ‖pairProj (generators Plane₂) p q‖ = ‖pairProj (gaussianSet Plane₂) p q‖ := by
  have h := exchange_pair_congr exchangeLaw_gaussian.inverse_fourier
    exchangeLaw_gaussian p q p q
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [@InnerProductSpace.norm_sq_eq_re_inner ℂ _ _ _ _ _,
      @InnerProductSpace.norm_sq_eq_re_inner ℂ _ _ _ _ _]
  exact congrArg Complex.re h

theorem pair_fourier_eq (p q : PlaneH) :
    ‖pairProj (generators Plane₂) p q‖ =
      ‖pairProj (gaussianSet Plane₂) (DimFlow.fourier Plane₂ p) (DimFlow.fourier Plane₂ q)‖ := by
  have h := unitary_pair (DimFlow.fourier Plane₂) (generators Plane₂) p q p q
  rw [generators_image] at h
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [@InnerProductSpace.norm_sq_eq_re_inner ℂ _ _ _ _ _,
      @InnerProductSpace.norm_sq_eq_re_inner ℂ _ _ _ _ _]
  exact congrArg Complex.re h

theorem approx_pair_le (n : ℕ) (p q : PlaneH) :
    ‖pairProj (generators Plane₂) (approx Plane₂ n p) (approx Plane₂ n q)‖ ≤
      ‖pairProj (generators Plane₂) p q‖ := by
  rw [pair_fourier_eq,approx_apply,approx_apply,
      LinearIsometryEquiv.apply_symm_apply,LinearIsometryEquiv.apply_symm_apply]
  refine (pair_cut_le n _ _).trans ?_
  rw [← pair_fourier_eq,pair_generators_eq,pair_generators_eq]
  exact pair_cut_le n p q

end Strichartz.Free.Smooth
