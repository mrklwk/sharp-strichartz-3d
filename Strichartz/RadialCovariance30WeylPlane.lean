module

public import Strichartz.RadialCovariance30WeylLine
import all Strichartz.RadialCovariance30WeylLine
public import Strichartz.RadialCovariance30Plane
import all Strichartz.RadialCovariance30Plane

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Exact Galilean covariance on the plane, including arbitrary L2 inputs. -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.RadialCovariance

variable {E : Type} [NormedAddCommGroup E]
def boostPhase (t : ℝ) (p : E) : ℂ := Complex.exp (↑(-t*‖p‖^2)*Complex.I)
theorem boostPhase_norm (t : ℝ) (p : E) : ‖boostPhase t p‖=1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem boostPhase_line (t p : ℝ) : boostPhase t p=Complex.exp (-(Complex.I*t*(p:ℂ)^2)) := by
  rw [boostPhase,Real.norm_eq_abs,sq_abs]
  congr 1
  push_cast
  ring

theorem boostPhase_plane (t : ℝ) (p : Plane₂) :
    boostPhase t p=boostPhase t p.ofLp.1*boostPhase t p.ofLp.2 := by
  rw [boostPhase,boostPhase,boostPhase,← Complex.exp_add,WithLp.prod_norm_sq_eq_of_L2]
  congr 1
  rw [show WithLp.fst p=p.ofLp.1 from rfl,show WithLp.snd p=p.ofLp.2 from rfl]
  push_cast
  ring

theorem modulationPhase_plane (p x : Plane₂) :
    modulationPhase p x=modulationPhase p.ofLp.1 x.ofLp.1*
      modulationPhase p.ofLp.2 x.ofLp.2 := by
  unfold modulationPhase
  rw [← Complex.exp_add,WithLp.prod_inner_apply]
  congr 1
  push_cast
  ring

theorem weyl_factor (y p : Plane₂) (f g : LineH) :
    weyl y p (Cube.separatedInput f g)=
      Cube.separatedInput (weyl y.ofLp.1 p.ofLp.1 f) (weyl y.ofLp.2 p.ofLp.2 g) := by
  apply Lp.ext
  have he := Cube.prodFn_congr (weyl_ae y.ofLp.1 p.ofLp.1 f) (weyl_ae y.ofLp.2 p.ofLp.2 g)
  have hf := (measurePreserving_sub_right volume y).quasiMeasurePreserving.ae (Cube.factor_ae f g)
  filter_upwards [weyl_ae y p (Cube.separatedInput f g),hf,
    Cube.factor_ae (weyl y.ofLp.1 p.ofLp.1 f) (weyl y.ofLp.2 p.ofLp.2 g),he]
    with x h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₃]
  change (weyl y.ofLp.1 p.ofLp.1 f) x.ofLp.1*(weyl y.ofLp.2 p.ofLp.2 g) x.ofLp.2=_ at h₄
  rw [h₄,modulationPhase_plane]
  change (modulationPhase p.ofLp.1 x.ofLp.1*modulationPhase p.ofLp.2 x.ofLp.2)*
    (f (x.ofLp.1-y.ofLp.1)*g (x.ofLp.2-y.ofLp.2))=
    (modulationPhase p.ofLp.1 x.ofLp.1*f (x.ofLp.1-y.ofLp.1))*
    (modulationPhase p.ofLp.2 x.ofLp.2*g (x.ofLp.2-y.ofLp.2))
  ring

theorem plane_weyl_flow (y p : Plane₂) (t : ℝ) (f : PlaneH) :
    planeFlow t (weyl y p f)=boostPhase t p • weyl (y+(2*t) • p) p (planeFlow t f) := by
  let S : PlaneH →L[ℂ] PlaneH := (DimFlow.evolve t).toLinearIsometry.toContinuousLinearMap.comp
    (weyl y p).toLinearIsometry.toContinuousLinearMap
  let T : PlaneH →L[ℂ] PlaneH := boostPhase t p •
    ((weyl (y+(2*t) • p) p).toLinearIsometry.toContinuousLinearMap.comp
      (DimFlow.evolve t).toLinearIsometry.toContinuousLinearMap)
  have he : S=T := plane_clm_ext S T (by
    intro g h
    change planeFlow t (weyl y p (Cube.separatedInput g h))=
      boostPhase t p • weyl (y+(2*t) • p) p (planeFlow t (Cube.separatedInput g h))
    rw [weyl_factor,Cube.flow_factor,line_weyl_flow,line_weyl_flow,plane_factor_smul,
      Cube.flow_factor,weyl_factor,boostPhase_plane,boostPhase_line,boostPhase_line]
    rfl)
  exact congrArg (fun L : PlaneH →L[ℂ] PlaneH => L f) he

theorem line_weyl_flow_norm (y p t : ℝ) (f : LineH) :
    ∀ᵐ x ∂volume, ‖lineFlow t (weyl y p f) x‖=‖lineFlow t f (x-(y+2*t*p))‖ := by
  rw [line_weyl_flow,← boostPhase_line]
  filter_upwards [Lp.coeFn_smul (boostPhase t p) (weyl (y+2*t*p) p (lineFlow t f)),
    weyl_ae (y+2*t*p) p (lineFlow t f)] with x h₁ h₂
  rw [h₁,Pi.smul_apply,smul_eq_mul,h₂,norm_mul,boostPhase_norm,one_mul,
    norm_mul,modulationPhase_norm,one_mul]

theorem plane_weyl_flow_norm (y p : Plane₂) (t : ℝ) (f : PlaneH) :
    ∀ᵐ x ∂volume, ‖planeFlow t (weyl y p f) x‖=‖planeFlow t f (x-(y+(2*t) • p))‖ := by
  rw [plane_weyl_flow]
  filter_upwards [Lp.coeFn_smul (boostPhase t p) (weyl (y+(2*t) • p) p (planeFlow t f)),
    weyl_ae (y+(2*t) • p) p (planeFlow t f)] with x h₁ h₂
  rw [h₁,Pi.smul_apply,smul_eq_mul,h₂,norm_mul,boostPhase_norm,one_mul,
    norm_mul,modulationPhase_norm,one_mul]

end Strichartz.Free.RadialCovariance
