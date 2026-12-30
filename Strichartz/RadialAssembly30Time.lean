module

public import Strichartz.RadialAssembly30Scalar
import all Strichartz.RadialAssembly30Scalar
public import Strichartz.RadialChecks30
import all Strichartz.RadialChecks30

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Exact polynomial quantities used in the radial time boxes. The only
nonpolynomial time factor is replaced by its proved affine lower tangent. -/
noncomputable section
open Real
namespace Strichartz.Free.TwoArcs

structure TimeRow where
  coefficients : Center.Coefficients
  a : ℝ
  β : ℝ
  j : ℝ
  p : ℝ
  q₀ : ℝ
  q₁ : ℝ

namespace TimeRow
variable (r : TimeRow)

def data (t : ℝ) : Data := fromParameters r.coefficients r.a r.β r.j r.p r.q₀ r.q₁ t
def radius (t : ℝ) : ℝ := 1-r.a*(1+t^2)
def amp (t : ℝ) : ℝ := 2*t*r.radius t*(1-r.j)
def square (t : ℝ) : ℝ := r.j^2*(r.radius t)^2
def H (t : ℝ) : ℝ := (1-r.j^2)*(r.radius t)^2-r.coefficients.c₀*r.amp t+r.β*(1+t^2)^2
def D (t : ℝ) : ℝ := (269/375)*r.H t+α*(2*r.coefficients.c₁*r.q₁*r.amp t+2*r.p*r.square t)
def L (t : ℝ) : ℝ := α*(r.coefficients.c₃*r.q₀⁻¹^2*r.amp t+r.p⁻¹^2*r.square t)
def X (t : ℝ) : ℝ := α*(2*r.coefficients.c₂*r.q₁*r.amp t+2*r.p*t^2)
def M (t : ℝ) : ℝ := α*r.coefficients.c₄*(805/1000)*r.q₀⁻¹^2*r.amp t
def rootTangent (c Z t : ℝ) : ℝ := Z+2*c*(t-c)/(3*Z^2)
def J (c Z t : ℝ) : ℝ := r.D t+r.L t+r.M t+r.H t/3+α*r.p⁻¹^2*t^2/3-
  (999999/1000000)*((1-r.a)^2+r.β)*rootTangent c Z t

theorem data_amp (t : ℝ) : (r.data t).amp t=r.amp t := by
  exact fromParameters_amp _ _ _ _ _ _ _ _

theorem data_coef (t : ℝ) : (r.data t).coef t=r.H t := by
  exact fromParameters_coef _ _ _ _ _ _ _ _

theorem data_plane (t : ℝ) : (r.data t).plane t=r.D t := by
  unfold Data.plane
  rw [data_amp,data_coef]
  dsimp [D,data,fromParameters,square,radius,Schmidt.w]
  ring

theorem data_sixth (t : ℝ) : (r.data t).sixth t=r.L t := by
  unfold Data.sixth
  rw [data_amp]
  dsimp [L,data,fromParameters,square,radius,Schmidt.w]
  ring

theorem data_mixed (t : ℝ) : (r.data t).mixed t=r.X t := by
  unfold Data.mixed
  rw [data_amp]
  dsimp [X,data,fromParameters]
  ring

theorem data_tenth (t : ℝ) : (r.data t).tenth t=r.H t/3+r.M t := by
  unfold Data.tenth
  rw [data_amp,data_coef]
  dsimp [M,data,fromParameters]
  ring

theorem data_base_tangent (c Z t : ℝ) : (r.data t).base t (rootTangent c Z t)=r.J c Z t := by
  unfold Data.base
  rw [data_plane,data_sixth,data_tenth]
  dsimp [J,data,fromParameters]
  ring

theorem data_base_le {t c Z y : ℝ} (hC : 0≤(1-r.a)^2+r.β)
    (ht : 0≤t) (ht1 : t≤1) (hc : 0≤c) (hc1 : c≤1)
    (hZ : 0<Z) (hZ3 : Z^3=1+c^2) (hy : 0≤y) (hy3 : y^3=1+t^2) :
    (r.data t).base t y≤r.J c Z t := by
  rw [←data_base_tangent]
  exact Data.base_le_tangent _ hC ht ht1 hc hc1 hZ hZ3 hy hy3

open ArcBounds

def adjustedJ (c Z t k S I₁ I₂ E₁ E₂ : ℝ) : ℝ :=
  r.J c Z t+r.amp t*(k*S-I₁-I₂-E₁-E₂)
def adjustedD (t J₂ : ℝ) : ℝ := r.D t-r.amp t*(J₂/(439/1000))
def adjustedL (t J₁ : ℝ) : ℝ := r.L t+3/2*((r.H t/3+r.M t)*(46/100)-r.amp t*J₁)

theorem intercept_tangent (P Q : ArcBounds.Profile) (c Z t t₁ k E₁ E₂ : ℝ) :
    intercept P Q t₁ ((r.data t).base t (rootTangent c Z t)) ((r.data t).amp t)
      (k*sumLimit t₁-E₁-E₂)=
    r.adjustedJ c Z t k (sumLimit t₁) (P.I 0 lineMax) (Q.I (planeMin t₁) planeMax) E₁ E₂ := by
  rw [data_base_tangent,data_amp]
  unfold intercept adjustedJ
  ring

theorem planarCoeff_eq (Q : ArcBounds.Profile) (t t₁ : ℝ) :
    planarCoeff Q t₁ ((r.data t).plane t) ((r.data t).amp t)=r.adjustedD t (Q.J (planeMin t₁) planeMax) := by
  rw [data_plane,data_amp]
  rfl

theorem lineCoeff_eq (P : ArcBounds.Profile) (t : ℝ) :
    lineCoeff P ((r.data t).sixth t) ((r.data t).tenth t) ((r.data t).amp t)=r.adjustedL t (P.J 0 lineMax) := by
  rw [data_sixth,data_tenth,data_amp]
  rfl

end TimeRow
end Strichartz.Free.TwoArcs
