module

public import Strichartz.SwapCircleGeom
import all Strichartz.SwapCircleGeom
public import Strichartz.SwapCircleProduct
import all Strichartz.SwapCircleProduct
public import Strichartz.ExchangeLaw
import all Strichartz.ExchangeLaw

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # The exchange coefficient as a planar reflection -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Strichartz.Free
open ProductL2

def circleSplit (θ : ℝ) (x : Plane₂ × ℝ) :=
  (circleRotation θ (WithLp.toLp 2 x)).ofLp

theorem circleSplit_preserving (θ : ℝ) :
    MeasurePreserving (circleSplit θ) ((volume : Measure Plane₂).prod (volume : Measure ℝ))
      (volume.prod volume) :=
  split_preserving.comp ((circleRotation θ).measurePreserving.comp join_preserving)

theorem circleSplit_exchange (θ : ℝ) (x : (Plane₂ × ℝ) × (Plane₂ × ℝ)) :
    Regroup.align (circleSplit θ) (exchange x) =
      (circleReflect θ (Regroup.align (circleSplit θ) x).1,(Regroup.align (circleSplit θ) x).2) := by
  simp only [Regroup.align,exchange,circleSplit,circleRotation_apply,WithLp.toLp_fst,
    WithLp.toLp_snd,WithLp.ofLp_toLp,circleReflect_mix]

theorem circleSplit_pull (θ : ℝ) (p : PlaneH) (a : LineH) :
    joinL2.symm (rotate (circleRotation θ) (separatedInput p a)) =
      Lp.compMeasurePreserving (circleSplit θ) (circleSplit_preserving θ) (tensor p a) := by
  apply Lp.ext
  filter_upwards [splitL2_ae (rotate (circleRotation θ) (separatedInput p a)),
    join_preserving.quasiMeasurePreserving.ae (rotate_ae (circleRotation θ) (separatedInput p a)),
    ((circleRotation θ).measurePreserving.comp join_preserving).quasiMeasurePreserving.ae
      (joinL2_ae (tensor p a)),
    Lp.coeFn_compMeasurePreserving (tensor p a) (circleSplit_preserving θ)] with x h₁ h₂ h₃ h₄
  exact h₁.trans (h₂.trans (h₃.trans h₄.symm))

def circleTwist (θ : ℝ) (p : PairH) : PairH :=
  Lp.compMeasurePreserving (circleReflect θ) (circleReflect_preserving θ) p

theorem circleTwist_ae (θ : ℝ) (p : PairH) :
    ∀ᵐ x ∂((volume : Measure Plane₂).prod volume), circleTwist θ p x = p (circleReflect θ x) :=
  Lp.coeFn_compMeasurePreserving p (circleReflect_preserving θ)

theorem exchangeCoeff_circle (θ : ℝ) (p q r s : PlaneH) (a b c d : LineH) :
    exchangeCoeff (circleRotation θ) p q r s a b c d =
      ⟪a,c⟫_ℂ * ⟪b,d⟫_ℂ * ⟪tensor p q,circleTwist θ (tensor r s)⟫_ℂ := by
  simp only [exchangeCoeff,circleSplit_pull]
  exact Regroup.exchange_inner (circleSplit_preserving θ) (circleReflect_preserving θ)
    (circleSplit_exchange θ) p q r s a b c d

end Strichartz.Free
