module

public import Strichartz.SharpGaussFamily
import all Strichartz.SharpGaussFamily
public import Strichartz.FactorFlowFourier
import all Strichartz.FactorFlowFourier

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Gaussian test products in the physical plane and line coordinates

The two linear phases are independent. A shared complex quadratic coefficient
is what makes their product an isotropic three-dimensional Gaussian.
-/
noncomputable section
open MeasureTheory
namespace Strichartz.Free.Gauss

def Width {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasureSpace E] (a : ℂ) (p : Lp ℂ 2 (volume : Measure E)) : Prop :=
  ‖p‖ = 1 ∧ 0 < a.re ∧
    ∃ (C : ℂ) (b : E →L[ℝ] ℂ), C ≠ 0 ∧
      ∀ᵐ x ∂volume, p x = C * Complex.exp (-a*(↑‖x‖:ℂ)^2/2 + b x)

theorem Width.product {a : ℂ} {p : PlaneH} {q : LineH}
    (hp : Width a p) (hq : Width a q) : Gaussian (separatedInput p q) := by
  obtain ⟨hp₁,ha,C,b,hC,hp⟩ := hp
  obtain ⟨hq₁,_,D,c,hD,hq⟩ := hq
  apply ExponentialGaussian.gaussian _ (by rw [factor_norm,hp₁,hq₁,one_mul])
  let B : R3 →L[ℝ] ℂ :=
    b.comp (WithLp.fstL 2 ℝ Plane₂ ℝ) + c.comp (WithLp.sndL 2 ℝ Plane₂ ℝ)
  refine ⟨C*D,a,B,mul_ne_zero hC hD,ha,?_⟩
  have h₁ : ⇑p =ᵐ[volume] (fun x => C * Complex.exp (-a*(↑‖x‖:ℂ)^2/2 + b x)) := hp
  have h₂ : ⇑q =ᵐ[volume] (fun y => D * Complex.exp (-a*(↑‖y‖:ℂ)^2/2 + c y)) := hq
  filter_upwards [factor_ae p q,prodFn_congr h₁ h₂] with x hx he
  change p x.ofLp.1 * q x.ofLp.2 =
    C * Complex.exp (-a*(↑‖x.ofLp.1‖:ℂ)^2/2 + b x.ofLp.1) *
    (D * Complex.exp (-a*(↑‖x.ofLp.2‖:ℂ)^2/2 + c x.ofLp.2)) at he
  have hB : B x = b x.ofLp.1 + c x.ofLp.2 := rfl
  have hnorm : (↑‖x‖:ℂ)^2 = (↑‖x.ofLp.1‖:ℂ)^2 + (↑‖x.ofLp.2‖:ℂ)^2 := by
    exact_mod_cast WithLp.prod_norm_sq_eq_of_L2 x
  rw [hx,he,hB,hnorm,mul_mul_mul_comm,← Complex.exp_add]
  congr 2
  ring

end Strichartz.Free.Gauss
