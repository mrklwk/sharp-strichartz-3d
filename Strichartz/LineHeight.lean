module

public import Strichartz.ArcSmall
import all Strichartz.ArcSmall
public import Strichartz.LineTangentTail
import all Strichartz.LineTangentTail

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The planar mixed moment and the normalization of the variation. -/
noncomputable section
open MeasureTheory Real
namespace Strichartz.Free
open Lens Variational Extract
namespace LineScalar

def moment (g : PlaneH) :=
  (∫ t, (√(Strichartz.mass volume (fun x => planeRep g (t,x))))^3)/constant
def height (g : PlaneH) := ((moment g)^2)^((3:ℝ)⁻¹)
theorem height_cube (g : PlaneH) : (height g)^3 = (moment g)^2 := by
  simpa [height] using Real.rpow_inv_natCast_pow (n:=3) (sq_nonneg (moment g)) (by decide)

theorem moment_nonneg (g : PlaneH) : 0 ≤ moment g :=
  div_nonneg (integral_nonneg fun _ => pow_nonneg (sqrt_nonneg _) _) constant_pos.le

theorem moment_ceiling {g : PlaneH} (hg : ‖g‖ = 1) :
    moment g ≤ 269/250*(1-Stability.D g) := by
  obtain ⟨hi,he⟩ := plane_moment g hg
  let m := fun t => Strichartz.mass volume (fun x => planeRep g (t,x))
  have hh : (∫ t, (√(m t))^3) ≤ (1/4)*(1-Stability.D g) := by
    erw [← he,integral_prod _ hi,← integral_const_mul]
    apply integral_mono_of_nonneg (ae_of_all _ fun _ => pow_nonneg (sqrt_nonneg _) _)
      (hi.integral_prod_left.const_mul _)
    filter_upwards [hi.prod_right_ae] with t ht
    obtain ⟨h₁,h₂⟩ := plane_unit hg t
    have hn : 0 ≤ m t := integral_nonneg fun _ => by positivity
    have ha := young_slice (sqrt_nonneg (m t)) h₁ h₂ ht
    have hx : m t * √(m t) = (√(m t))^3 := by
      rw [pow_succ,Real.sq_sqrt hn]
    unfold m at hx ha ⊢
    linarith only [ha,hx]
  have hc : 232379/1000000 ≤ constant := by
    apply (sq_le_sq₀ (by norm_num) constant_pos.le).mp
    rw [constant,mul_pow,← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 3/5),
      show (3/2:ℝ)*↑(2:ℕ) = ↑(3:ℕ) by norm_num,Real.rpow_natCast]
    norm_num
  have hn : 0 ≤ 1-Stability.D g := he ▸ integral_nonneg fun _ => by positivity
  unfold moment
  rw [div_le_iff₀ constant_pos]
  unfold m at hh
  linarith only [hh,hn,mul_le_mul_of_nonneg_right hc hn]

theorem tensor_moment (v : LineH) :
    moment (lineSquare v) = J (separatedInput (lineSquare v) v)/constant := by
  unfold moment
  rw [← (slice_full _).2]
  congr 1
  apply integral_congr_ae
  filter_upwards with t
  have h := product_mass (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (f := fun z => planeRep (lineSquare v) (t,z))
    (g := fun y => lineRep v (t,y)) (v := fun y => lineRep v (t,y))
    (Cube.flow_factor_rep t v v)
  have hn : 0 ≤ Strichartz.mass volume (fun y => lineRep v (t,y)) :=
    integral_nonneg fun _ => by positivity
  erw [slice_cube,h,← sq,Real.sqrt_sq hn]

end LineScalar
namespace Decomposition
open LineScalar
variable {F : H} {ι : Type} (d : Decomposition F ι) {a : ℂ} {p : LineH}
local notation "o₁" => (Sum.inl () : Unit ⊕ ι)

theorem line_height : height (lineSquare (d.v o₁))^3 = (1-d.gapG)^2 := by
  rw [height_cube,tensor_moment,gapG,sub_sub_cancel]; rfl

theorem exact_line (hp : d.BestLine a p) (hu : d.miss p = 0) : d.gapG = 0 := by
  have hn := d.line_remainder_sq hp
  rw [hu] at hn
  have hr := norm_eq_zero.mp (sq_eq_zero_iff.mp hn)
  have he : d.lineHit p = 1 := by
    unfold miss at hu
    nlinarith only [hu,d.best_line_pos hp]
  rw [lineRemainder,he,Complex.ofReal_one,one_smul] at hr
  have hg : Gaussian d.lineCube := by
    rw [lineCube,sub_eq_zero.mp hr]
    exact (hp.1.pair hp.1).product hp.1
  rw [gapG,hg.value_eq,div_self constant_pos.ne',sub_self]

end Decomposition
end Strichartz.Free
