module

public import Strichartz.ArcJointSplit
import all Strichartz.ArcJointSplit

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! A single necessary inequality for every measurable set of times,
paired with the two losses of the line input. -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace
namespace Strichartz
namespace Schmidt.Joint

theorem cube {x y : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1/3) (hy : 0 < y) (he : y^3 = 1+x) :
    1+x/3-x^2/9+x^3/20 ≤ y := by
  have hc : (1+x/3-x^2/9+x^3/20)^3 ≤ y^3 := by
    rw [he]
    have h (i : ℕ) := mul_le_mul_of_nonneg_left hu (pow_nonneg hx i)
    linarith only [h 3,h 6,h 8,pow_nonneg hx 3,pow_nonneg hx 5,pow_nonneg hx 6,pow_nonneg hx 8]
  exact le_of_not_gt fun hn => (pow_lt_pow_left₀ hn hy.le (by decide : 3 ≠ 0)).not_ge hc

def loss (a β C t k D x V δ q₀ q₁ M : ℝ) :=
  Q a β t k*(1/3+71722/100000*(1-D)-δ/3) +
    (112867/300000) * (A a t k * (q₁*(3397/1000*(1-D)+516/10000*x) +
      Free.Center.lineRate q₀*(7047/10000*(1-V) + 9987/10000*(805/1000)*(1-δ)) - M)
      + 2*(k^2*(1-D)+t^2*x)+(k^2*(1-V)+t^2/3)) -
    999999/1000000*(1+t^2/3-(t^2)^2/9+(t^2)^3/20)*C

def equal (a β C t k D x V δ : ℝ) :=
  loss a β C t k D x V δ 1 1 0

end Schmidt.Joint
namespace Free.Decomposition
open Lens Variational SmoothMax Schmidt.Joint
variable {F : H} {ι : Type} (d : Decomposition F ι) [Countable ι] [Nonempty ι] {n : ℕ}
  {a β C σ k q₀ q₁ : ℝ}

set_option maxHeartbeats 1800000 in
theorem joint_arc (h : LateMaximum n F) (hs : SupportingLine a β C σ)
    (hC : 0 < C) (hσ : 3*σ ≤ 10*C) (ha : 0 ≤ Schmidt.Joint.A a d.t k)
    (hq : 0 ≤ Q a β d.t k) (h₀ : 0 < q₀) (h₁ : q₀ ≤ q₁)
    {I : Set ℝ} (hI : MeasurableSet I) :
    0 < loss a β C d.t k (1-d.headPlane) d.mixedPlane d.gap₆ d.gap₁₀ q₀ q₁
      (d.planeSaving I q₀ q₁ + d.lineSaving I q₀ q₁) := by
  have ht₀ : 0 ≤ d.t := div_nonneg (sqrt_nonneg _) d.first_pos.le
  have ht := (d.leader h).2
  let y := (Schmidt.w d.t) ^ ((3:ℝ)⁻¹)
  have hw : 0 < Schmidt.w d.t := by unfold Schmidt.w; positivity
  have hy : 0 < y := Real.rpow_pos_of_pos hw _
  have he : y^3 = Schmidt.w d.t := by
    simpa [y] using Real.rpow_inv_natCast_pow (n := 3) hw.le (by decide)
  have hb : d.first⁻¹ ≤ 2 := by
    rw [inv_le_iff_one_le_mul₀ d.first_pos]
    nlinarith only [d.first_pos,(d.late_concentration h).1]
  have hi : ⟪F,d.G⟫_ℝ = d.first := d.direction_pair (.inl ())
  have hu := signed_margin d.unit h.2.2.2.2 d.G_unit hs hC hσ
    (inv_nonneg.mpr d.first_pos.le) hb hy (he.trans d.first_scale.symm)
    (by rw [hi,inv_mul_cancel₀ d.first_pos.ne'])
  rw [d.first_scale,d.joint_split a β k] at hu
  have hm := mul_le_mul_of_nonneg_left (d.arc_center h₀ h₁ hI) ha
  have hp := mul_le_mul_of_nonneg_left d.product_gaps hq
  have hr := mul_le_mul_of_nonneg_left (Schmidt.Joint.cube (sq_nonneg d.t)
    (by linarith only [pow_le_pow_left₀ ht₀ ht.le 2]) hy he) (mul_nonneg law.value_pos.le hC.le)
  apply lt_of_mul_lt_mul_left _ law.value_pos.le
  unfold loss
  unfold Center.scale at hm
  unfold quad at hu
  linarith only [hu,hm,hp,hr,d.quadratic_gaps k]

theorem joint_equal (h : LateMaximum n F) (hs : SupportingLine a β C σ)
    (hC : 0 < C) (hσ : 3*σ ≤ 10*C) (ha : 0 ≤ Schmidt.Joint.A a d.t k)
    (hq : 0 ≤ Q a β d.t k) :
    0 < equal a β C d.t k (1-d.headPlane) d.mixedPlane d.gap₆ d.gap₁₀ := by
  simpa only [equal,planeSaving,lineSaving,sub_self,zero_mul,add_zero] using
    d.joint_arc h hs hC hσ ha hq (q₀:=1) zero_lt_one le_rfl MeasurableSet.empty

end Free.Decomposition
end Strichartz
