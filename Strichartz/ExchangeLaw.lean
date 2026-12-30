module

public import Strichartz.FactorInput
import all Strichartz.FactorInput
public import Strichartz.PairProjection
import all Strichartz.PairProjection
public import Strichartz.PolarDefs
import all Strichartz.PolarDefs
public import Strichartz.PuritySwapMap
import all Strichartz.PuritySwapMap
public import Strichartz.RotateBasic
import all Strichartz.RotateBasic

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Exchange coefficients and the averaged exchange law -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Strichartz.Free
open Lens ProductL2

def exchangeCoeff (B : Rotation) (p q r s : PlaneH) (x y z w : LineH) : ℂ :=
  let a := joinL2.symm (rotate B (separatedInput p x))
  let b := joinL2.symm (rotate B (separatedInput q y))
  let c := joinL2.symm (rotate B (separatedInput r z))
  let e := joinL2.symm (rotate B (separatedInput s w))
  ⟪tensor a b, swap (tensor c e)⟫_ℂ

def ExchangeLaw (A : ℝ → Rotation) (S : Set PlaneH) : Prop :=
  ∀ (p q r s : PlaneH) (x y z w : LineH),
    Integrable (fun θ => exchangeCoeff (A θ) p q r s x y z w) angle ∧
    (∫ θ, exchangeCoeff (A θ) p q r s x y z w ∂angle) =
      ⟪x,z⟫_ℂ * ⟪y,w⟫_ℂ * ⟪pairProj S p q,pairProj S r s⟫_ℂ

theorem continuous_exchangeCoeff (p q r s : PlaneH) (x y z w : LineH) :
    Continuous (fun B => exchangeCoeff B p q r s x y z w) := by
  have hc (g : PlaneH) (v : LineH) :
      Continuous (fun B => joinL2.symm (rotate B (separatedInput g v))) :=
    joinL2.symm.continuous.comp (continuous_rotate _)
  have ht (g h : PlaneH) (v u : LineH) : Continuous (fun B =>
      tensor (joinL2.symm (rotate B (separatedInput g v)))
        (joinL2.symm (rotate B (separatedInput h u)))) :=
    (continuous_tensor _ _).comp ((hc g v).prodMk (hc h u))
  exact (ht p q x y).inner ((swapMap _ _).continuous.comp (ht r s z w))

theorem ExchangeLaw.of_continuous {A : ℝ → Rotation} {S : Set PlaneH}
    (ha : Continuous A) (he : ∀ (p q r s : PlaneH) (x y z w : LineH),
      (∫ θ, exchangeCoeff (A θ) p q r s x y z w ∂angle) =
        ⟪x,z⟫_ℂ * ⟪y,w⟫_ℂ * ⟪pairProj S p q,pairProj S r s⟫_ℂ) : ExchangeLaw A S := by
  intro p q r s x y z w
  refine ⟨?_,he p q r s x y z w⟩
  have hc := continuous_exchangeCoeff p q r s x y z w
  obtain ⟨C,hC⟩ := isCompact_univ.bddAbove_image hc.norm.continuousOn
  refine (integrable_const C).mono' (hc.comp ha).aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun θ => hC (Set.mem_image_of_mem _ (Set.mem_univ (A θ)))

end Strichartz.Free
