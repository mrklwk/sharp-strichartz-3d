module

public import Strichartz.MomentumWave
import all Strichartz.MomentumWave
public import Strichartz.UniqueTensors
import all Strichartz.UniqueTensors

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Factoring the Fourier integral of a tensor over the conserved quantities -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace
namespace Strichartz.Free.Collision
open ProductL2
variable {X Y E : Type} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem integrable_tensor {f : Lp ℂ 2 μ} {g : Lp ℂ 2 ν}
    (hf : Integrable (⇑f) μ) (hg : Integrable (⇑g) ν) :
    Integrable (⇑(tensor f g)) (μ.prod ν) :=
  (hf.mul_prod hg).congr (by filter_upwards [tensor_ae f g] with z hz using hz.symm)

theorem wave_tensor [SigmaFinite μ] [SigmaFinite ν] (P : X → E) (Q : Y → E)
    (f : Lp ℂ 2 μ) (g : Lp ℂ 2 ν) (y : E) :
    wave (fun z : X × Y => P z.1 + Q z.2) (tensor f g) y = wave P f y * wave Q g y := by
  unfold wave
  refine Eq.trans ?_ (integral_prod_mul (L := ℂ) (μ := μ) (ν := ν)
    (fun x => Complex.exp (↑(-2*π*⟪P x,y⟫_ℝ) * Complex.I) * f x)
    (fun x => Complex.exp (↑(-2*π*⟪Q x,y⟫_ℝ) * Complex.I) * g x))
  apply integral_congr_ae
  filter_upwards [tensor_ae f g] with z hz
  rw [hz,inner_add_left,mul_add,Complex.ofReal_add,add_mul,Complex.exp_add]
  ring

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem wave_pair (p q : Lp ℂ 2 (volume : Measure E)) (y : Spacetime E) :
    wave pairMomentum (tensor p q) y = wave momentum p y * wave momentum q y :=
  wave_tensor momentum momentum p q y

theorem wave_triple (p q r : Lp ℂ 2 (volume : Measure E)) (y : Spacetime E) :
    wave tripleMomentum (tensor p (tensor q r)) y =
      wave momentum p y * (wave momentum q y * wave momentum r y) := by
  rw [← wave_pair]
  exact wave_tensor momentum pairMomentum p (tensor q r) y

end Strichartz.Free.Collision
