module

public import Strichartz.SmoothLeading
import all Strichartz.SmoothLeading
public import Strichartz.ArcBounds
import all Strichartz.ArcBounds

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Exact overlap constraints from the original Schmidt series

The argument is valid even when the residual vanishes. The estimate loses
only the projections onto the two orthogonal complements. No regularizer
acts on the Gaussian test vector or on either Schmidt factor.
-/
noncomputable section
open MeasureTheory Filter Real
open scoped InnerProductSpace
namespace Strichartz.Free.Decomposition
open ArcBounds Variational
variable {F : H} {ι : Type} (d : Decomposition F ι)
local notation "o₁" => (Sum.inl () : Unit ⊕ ι)

def planeHit (p : PlaneH) := ‖⟪d.g o₁,p⟫_ℂ‖
def lineHit (q : LineH) := ‖⟪d.v o₁,q⟫_ℂ‖

private theorem projected {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {u x : E} (hu : ‖u‖ = 1) (hx : ‖x‖ = 1) :
    ‖x - ⟪u,x⟫_ℂ • u‖ ^ 2 = 1-‖⟪u,x⟫_ℂ‖^2 := by
  have h : ⟪u,x-⟪u,x⟫_ℂ • u⟫_ℂ = 0 := by
    rw [inner_sub_right,inner_smul_right,inner_self_eq_norm_sq_to_K,hu]
    norm_num
  have he := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (⟪u,x⟫_ℂ • u)
    (x-⟪u,x⟫_ℂ • u) (by rw [inner_smul_left,h,mul_zero])
  rw [add_sub_cancel, norm_smul,hu,mul_one,hx] at he
  linarith only [he]

private theorem remainder_norm_aux {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u x : E} {a : ℝ} (hu : ‖u‖ = 1) (hx : ‖x‖ = 1) (ha : 0 < a) (hi : ⟪x,u⟫_ℝ = a) :
    ‖x - a • u‖ = √(1-a^2) := by
  have he := norm_sub_sq_real x (a • u)
  rw [hx,real_inner_smul_right,hi,norm_smul,hu,Real.norm_of_nonneg ha.le] at he
  rw [show 1-a^2 = ‖x - a • u‖^2 by linarith only [he]]
  exact (Real.sqrt_sq (norm_nonneg _)).symm

theorem remainder_norm : ‖F - d.first • d.G‖ = d.tail :=
  remainder_norm_aux d.G_unit d.unit d.first_pos (d.direction_pair o₁)

private theorem project_remainder (p : PlaneH) (q : LineH) :
    ⟪F - d.first • d.G,separatedInput p q⟫_ℂ =
    ⟪F - d.first • d.G,separatedInput (p - ⟪d.g o₁,p⟫_ℂ • d.g o₁)
      (q - ⟪d.v o₁,q⟫_ℂ • d.v o₁)⟫_ℂ := by
  classical
  let p' := p - ⟪d.g o₁,p⟫_ℂ • d.g o₁
  let q' := q - ⟪d.v o₁,q⟫_ℂ • d.v o₁
  have h := d.tail_series
  unfold HasSum at h
  have h₁ := Tendsto.inner (𝕜 := ℂ) h (tendsto_const_nhds (x := separatedInput p q))
  have h₂ := Tendsto.inner (𝕜 := ℂ) h (tendsto_const_nhds (x := separatedInput p' q'))
  have he (i : ι) :
      ⟪(d.a (.inr i):ℂ) • separatedInput (d.g (.inr i)) (d.v (.inr i)),
        separatedInput p' q'⟫_ℂ =
      ⟪(d.a (.inr i):ℂ) • separatedInput (d.g (.inr i)) (d.v (.inr i)),
        separatedInput p q⟫_ℂ := by
    unfold p' q'
    rw [inner_smul_left,inner_smul_left,factor_inner,factor_inner,
      inner_sub_right,inner_sub_right,inner_smul_right,inner_smul_right,
      orthonormal_iff_ite.mp d.plane,orthonormal_iff_ite.mp d.line]
    simp
  simp only [sum_inner,he] at h₁ h₂
  exact tendsto_nhds_unique h₁ h₂

theorem product_bound {p : PlaneH} {q : LineH} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    d.first * (d.planeHit p * d.lineHit q) ≤ ‖⟪F,separatedInput p q⟫_ℂ‖ +
      d.tail * √((1-d.planeHit p^2)*(1-d.lineHit q^2)) := by
  let p' := p - ⟪d.g o₁,p⟫_ℂ • d.g o₁
  let q' := q - ⟪d.v o₁,q⟫_ℂ • d.v o₁
  have hs : √((1-d.planeHit p^2)*(1-d.lineHit q^2)) = ‖separatedInput p' q'‖ := by
    rw [planeHit,lineHit,← projected (d.plane.norm_eq_one _) hp,
      ← projected (d.line.norm_eq_one _) hq,← mul_pow,Real.sqrt_sq (by positivity),factor_norm]
  have he := @norm_inner_le_norm ℂ H _ _ _ (F - d.first • d.G) (separatedInput p' q')
  rw [d.remainder_norm,← hs,← d.project_remainder p q,inner_sub_left] at he
  have hn := norm_sub_le ⟪F,separatedInput p q⟫_ℂ
    (⟪F,separatedInput p q⟫_ℂ - ⟪d.first • d.G,separatedInput p q⟫_ℂ)
  rw [sub_sub_cancel] at hn
  have hu := hn.trans (add_le_add le_rfl he)
  have hc : d.first • d.G = (d.first:ℂ) • d.G := (Complex.coe_smul d.first d.G).symm
  rw [hc,inner_smul_left,norm_mul,starRingEnd_apply,norm_star,
    Complex.norm_real,Real.norm_of_nonneg d.first_pos.le,G,factor_inner,norm_mul] at hu
  exact hu

theorem small_product {p : PlaneH} {q : LineH} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (hb : ‖⟪F,separatedInput p q⟫_ℂ‖^2 ≤ 191/1000) :
    d.planeHit p * d.lineHit q - d.t*√((1-d.planeHit p^2)*(1-d.lineHit q^2)) ≤
      radius d.t := by
  have hu : ‖⟪F,separatedInput p q⟫_ℂ‖ ≤ d.first*radius d.t := by
    have hp := d.first_pos
    apply le_of_sq_le_sq _ (by unfold radius; positivity)
    rw [mul_pow,radius,Real.sq_sqrt (by positivity)]
    linarith only [hb,d.scale_id]
  have hs := d.product_bound hp hq
  apply le_of_mul_le_mul_left _ d.first_pos
  have he : d.first * d.t = d.tail := mul_div_cancel₀ _ d.first_pos.ne'
  rw [mul_sub,← mul_assoc d.first d.t,he]
  linarith only [hu,hs]

end Strichartz.Free.Decomposition
