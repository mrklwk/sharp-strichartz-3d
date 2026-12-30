module

public import Strichartz.MultiplierReplacement
import all Strichartz.MultiplierReplacement
public import Strichartz.BestLineFullEnergy
import all Strichartz.BestLineFullEnergy

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The full Gaussian replacement bound for the actual three-dimensional
Schmidt decomposition. This discharges the original MultiplierBound predicate. -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free
open Lens Gauss.Line.Fock Gauss.Line.Fock.Basis Strichartz.Schmidt.Replace
set_option maxHeartbeats 2000000
namespace Decomposition
variable {F : H} {ι : Type} [Nonempty ι] [Countable ι] (d : Decomposition F ι)
  {a : ℂ} {p : LineH}
local notation "o₁" => (Sum.inl () : Unit ⊕ ι)

theorem multiplier_bound (hp : d.BestLine a p) (hD : 0<1-d.headPlane)
    (hu₁ : d.miss p<1) : d.Multiplier p := by
  obtain ⟨c,phase,hphase,he,hM⟩ := d.normalized_schmidt_energy hp
  have hZ := d.multiplier_replacement_gram hp hu₁ c phase hphase he
  have hh := d.best_line_pos hp
  have ht : 0≤d.t := (div_pos d.tail_pos d.first_pos).le
  by_cases hu : 0<d.miss p
  · obtain ⟨b,hb,hb',hI,_,hr⟩ := d.remainder_cross_budget p hp.1.1 hu (by
      rwa [Stability.deficit_head])
    rw [Stability.deficit_head] at hI
    change ‖planarCrossMap (d.g o₁) (planeCoefficient p d.R)‖^2=
      (1-d.headPlane)*d.miss p*b at hI
    change 2*b≤‖planeCoefficient p d.R‖^2/d.miss p at hr
    have hupper := gram_reduction ht hh hu rfl (d.coefficient_projected_half p)
      (Complex.abs_re_le_norm (planarCrossMap (d.g o₁) (planeCoefficient p d.R))) hM hZ
    refine ⟨b,‖planarCrossMap (d.g o₁) (planeCoefficient p d.R)‖/d.lineHit p,
      ‖planeCoefficient p d.R‖^2/d.miss p,hb,hb',
      div_nonneg (norm_nonneg _) hh.le,?_,hr,hupper⟩
    rw [div_pow,hI,ratio]
    exact le_of_eq (by ring)
  have hu₀ : d.miss p=0 := le_antisymm (not_lt.mp hu) (d.miss_nonneg hp.1)
  have hm : d.lineHit p^2=1 := by
    unfold miss at hu₀
    linarith
  have hcoef : planeCoefficient p d.R=0 := d.remainder_coefficient_zero p hp.1.1 hm
  simp only [hu₀,hcoef,map_zero,norm_zero,zero_pow (by decide : 2≠0),
    Complex.zero_re,sub_zero,mul_zero,zero_div,zero_add,hm,div_one] at hZ hM
  refine ⟨0,0,0,le_rfl,by linarith only [d.mixedPlane_half],le_rfl,?_,by norm_num,?_⟩
  · simp [ratio,hu₀]
  · simp only [ratio,hu₀,zero_div,mul_zero,add_zero,sub_zero]
    unfold gramBound at hZ
    simp only [mul_zero,add_zero,hm,div_one,sub_sub_cancel] at hZ
    unfold upper
    norm_num only [zero_div,mul_zero,zero_mul,add_zero,sub_zero]
    nlinarith only [hZ,hM]

end Decomposition
end Strichartz.Free
