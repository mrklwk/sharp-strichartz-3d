module

public import Strichartz.RadialCovariance30Plane
import all Strichartz.RadialCovariance30Plane
public import Strichartz.RadialCovariance30Weyl
import all Strichartz.RadialCovariance30Weyl
public import Strichartz.FactorFlow
import all Strichartz.FactorFlow

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The physical symmetries respect the actual three-dimensional tensor decomposition. -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.RadialCovariance

theorem chirpPhase_tensor (κ : ℝ) (x : R3) :
    chirpPhase κ x=chirpPhase κ x.ofLp.1*chirpPhase κ x.ofLp.2 := by
  unfold chirpPhase
  rw [← Complex.exp_add,WithLp.prod_norm_sq_eq_of_L2]
  congr 1
  rw [show WithLp.fst x=x.ofLp.1 from rfl,show WithLp.snd x=x.ofLp.2 from rfl]
  push_cast
  ring

theorem chirp_tensor (κ : ℝ) (f : PlaneH) (g : LineH) :
    chirp κ (separatedInput f g)=separatedInput (chirp κ f) (chirp κ g) := by
  apply Lp.ext
  have he := prodFn_congr (chirp_ae κ f) (chirp_ae κ g)
  filter_upwards [chirp_ae κ (separatedInput f g),factor_ae f g,
    factor_ae (chirp κ f) (chirp κ g),he] with x h₁ h₂ h₃ h₄
  change chirpVector κ (separatedInput f g) x=_
  rw [h₁,h₂,h₃]
  change (chirp κ f) x.ofLp.1*(chirp κ g) x.ofLp.2=_ at h₄
  rw [h₄,chirpPhase_tensor]
  dsimp [prodFn]
  ring

theorem modulationPhase_tensor (p x : R3) :
    modulationPhase p x=modulationPhase p.ofLp.1 x.ofLp.1*
      modulationPhase p.ofLp.2 x.ofLp.2 := by
  unfold modulationPhase
  rw [← Complex.exp_add,WithLp.prod_inner_apply]
  congr 1
  push_cast
  ring

theorem weyl_tensor (y p : R3) (f : PlaneH) (g : LineH) :
    weyl y p (separatedInput f g)=
      separatedInput (weyl y.ofLp.1 p.ofLp.1 f) (weyl y.ofLp.2 p.ofLp.2 g) := by
  apply Lp.ext
  have he := prodFn_congr (weyl_ae y.ofLp.1 p.ofLp.1 f) (weyl_ae y.ofLp.2 p.ofLp.2 g)
  have hf := (measurePreserving_sub_right volume y).quasiMeasurePreserving.ae (factor_ae f g)
  filter_upwards [weyl_ae y p (separatedInput f g),hf,
    factor_ae (weyl y.ofLp.1 p.ofLp.1 f) (weyl y.ofLp.2 p.ofLp.2 g),he]
    with x h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₃]
  change (weyl y.ofLp.1 p.ofLp.1 f) x.ofLp.1*(weyl y.ofLp.2 p.ofLp.2 g) x.ofLp.2=_ at h₄
  rw [h₄,modulationPhase_tensor]
  change (modulationPhase p.ofLp.1 x.ofLp.1*modulationPhase p.ofLp.2 x.ofLp.2)*
    (f (x.ofLp.1-y.ofLp.1)*g (x.ofLp.2-y.ofLp.2))=
    (modulationPhase p.ofLp.1 x.ofLp.1*f (x.ofLp.1-y.ofLp.1))*
    (modulationPhase p.ofLp.2 x.ofLp.2*g (x.ofLp.2-y.ofLp.2))
  ring

end Strichartz.Free.RadialCovariance
