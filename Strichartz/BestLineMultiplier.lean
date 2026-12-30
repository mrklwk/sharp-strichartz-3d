module

public import Strichartz.LineTangentTail
import all Strichartz.LineTangentTail
public import Strichartz.RemainderMultiplier
import all Strichartz.RemainderMultiplier
public import Strichartz.RemainderCrossTerm
import all Strichartz.RemainderCrossTerm

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The multiplier and cross-term estimates for a closest line Gaussian.
The vanishing Hermite coefficients are consequences of optimality. -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Decomposition
open Gauss Gauss.Line.Fock Gauss.Line.Fock.Basis Strichartz.Schmidt.Replace
set_option maxHeartbeats 1000000

variable {F : H} {ι : Type} (d : Decomposition F ι) {a : ℂ} {p : LineH}
local notation "o₁" => (Sum.inl () : Unit ⊕ ι)

theorem best_line_hermite (hp : d.BestLine a p) :
    ∃ c z : ℂ, ‖z‖=1 ∧ p=z • unitPacket hp.1.2.1 c ∧
      d.v o₁=((d.lineHit p:ℂ)*z) • unitPacket hp.1.2.1 c+d.lineRemainder p ∧
      (∀ n, n<3 → (shifted hp.1.2.1 c).repr (d.lineRemainder p) n=0) ∧
      d.lineHit (unitPacket hp.1.2.1 c)=d.lineHit p := by
  obtain ⟨c,z,hz,he,hw⟩ := d.line_remainder_low hp
  rw [shifted_zero] at he
  refine ⟨c,z,hz,he,?_,?_,?_⟩
  · have hv := congrArg (fun v : LineH => (d.lineHit p:ℂ) • v) he
    rw [smul_smul] at hv
    rw [lineRemainder,hv,add_sub_cancel]
  · intro n hn
    rw [HilbertBasis.repr_apply_apply]
    exact inner_eq_zero_symm.mp (hw n hn)
  · unfold lineHit
    conv_rhs => rw [he,inner_smul_right,norm_mul,hz,one_mul]

theorem best_line_multiplier (hp : d.BestLine a p) :
    ∃ c z : ℂ, ‖z‖=1 ∧ p=z • unitPacket hp.1.2.1 c ∧
      (∀ n, n<3 → (shifted hp.1.2.1 c).repr (d.lineRemainder p) n=0) ∧
      Integrable (multiplierEnergy hp.1.2.1 c (d.lineRemainder p)) ∧
      (∫ t : ℝ, multiplierEnergy hp.1.2.1 c (d.lineRemainder p) t) ≤
        (201/1000:ℝ)*d.miss p := by
  obtain ⟨c,z,hz,he,_,hw,_⟩ := d.best_line_hermite hp
  refine ⟨c,z,hz,he,hw,multiplier_energy_integrable _ _ _,?_⟩
  have h := multiplier_time_high_required hp.1.2.1 c (d.lineRemainder p) hw
  rwa [d.line_remainder_sq hp] at h

variable [Nonempty ι] [Countable ι]

theorem best_line_remainder_multiplier (hp : d.BestLine a p) (hu : 0 < d.miss p) :
    ∃ c z : ℂ, ‖z‖=1 ∧ p=z • unitPacket hp.1.2.1 c ∧
      Integrable (multiplierEnergy hp.1.2.1 c (d.lineRemainder p)) ∧
      (∫ t : ℝ, multiplierEnergy hp.1.2.1 c (d.lineRemainder p) t) ≤
        (201/1000:ℝ)*d.miss p ∧
      Integrable (d.remainderMultiplierEnergy hp.1.2.1 c) ∧
      (∫ t : ℝ, d.remainderMultiplierEnergy hp.1.2.1 c t) ≤
        (271/1000:ℝ)*(1-‖planeCoefficient (unitPacket hp.1.2.1 c) d.R‖^2)-
          (7/100:ℝ)*(1-d.miss p)*‖planeCoefficient (unitPacket hp.1.2.1 c) d.R‖^2/
            d.miss p := by
  obtain ⟨c,z,hz,he,hv,hw,hh⟩ := d.best_line_hermite hp
  have h₁ := multiplier_time_high_required hp.1.2.1 c (d.lineRemainder p) hw
  rw [d.line_remainder_sq hp] at h₁
  refine ⟨c,z,hz,he,multiplier_energy_integrable _ _ _,h₁,
    (d.remainder_multiplier_integrable hp.1.2.1 c).1,?_⟩
  have h₂ := d.remainder_multiplier_time_normalized hp.1.2.1 c
    ((d.lineHit p:ℂ)*z) (d.lineRemainder p) hv hw (by rwa [hh])
  rw [hh] at h₂
  change _ ≤ 271/1000*(1-_)-7/100*(1-d.miss p)*_/(1-d.lineHit p^2)
  simpa only [miss,sub_sub_cancel] using h₂

end Strichartz.Free.Decomposition
