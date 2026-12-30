module

public import Strichartz.SharpGaussPacket
import all Strichartz.SharpGaussPacket
public import Strichartz.FactorFlowGroup
import all Strichartz.FactorFlowGroup

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Inner products along a family of Gaussian translates

The common unitary flow reduces the two profiles to time zero.
Their pointwise product then factors into the squared modulus of the
midpoint profile and the desired scalar.
-/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Gauss

private def bell (x q : R3) := Real.exp (-‖x+q‖^2/2)

private theorem bell_product (x q r : R3) :
    bell x q * bell x r = Real.exp (-‖r-q‖^2/4) *
      (bell x ((1/2:ℝ) • (q+r)) * bell x ((1/2:ℝ) • (q+r))) := by
  unfold bell
  rw [← Real.exp_add,← Real.exp_add,← Real.exp_add]
  congr 1
  simp only [norm_add_sq_real,norm_sub_sq_real,real_inner_smul_right,inner_add_right,
    norm_smul,mul_pow,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  rw [real_inner_comm q r]
  ring

private theorem bell_inner (A : ℂ) (x q r : R3) :
    ⟪A * ↑(bell x q),A * ↑(bell x r)⟫_ℂ =
      Complex.exp (-(↑‖r-q‖:ℂ)^2 / 4) *
        ⟪A * ↑(bell x ((1/2:ℝ) • (q+r))),A * ↑(bell x ((1/2:ℝ) • (q+r)))⟫_ℂ := by
  have he := congrArg Complex.ofReal (bell_product x q r)
  push_cast at he
  simp only [RCLike.inner_apply',map_mul,Complex.conj_ofReal]
  calc
    _ = (conj A * A) * (↑(bell x q) * ↑(bell x r)) := by ring
    _ = _ := by rw [he]; ring

private theorem wave_inner_zero {a : ℝ} (ha : 0 < a) (p q r : R3) {c : ℂ}
    (hc : ‖c‖ = 1) : ⟪wave ha 0 p q c, wave ha 0 p r c⟫_ℂ =
      Complex.exp (-(↑‖r-q‖:ℂ)^2 / 4) := by
  let m := (1/2:ℝ) • (q+r)
  let A := fun x => c * ↑(a^(3/2:ℝ)) * carrier p x * ↑(π ^ (-3/4:ℝ))
  have hw (u : R3) :
      ∀ᵐ x ∂volume, wave ha 0 p u c x = A x * ↑(bell (a • x) u) := by
    have hf := wave_ae ha 0 p u c
    rw [flow_zero] at hf
    filter_upwards [hf.trans (move_congr ha p u c gaussian_ae)] with x hx
    rw [hx,move,Complex.ofReal_mul]
    exact (mul_assoc _ _ _).symm
  have hm : ⟪wave ha 0 p m c,wave ha 0 p m c⟫_ℂ = 1 := by
    simp [inner_self_eq_norm_sq_to_K,(wave_gaussian ha 0 p m hc).unit]
  calc
    _ = Complex.exp (-(↑‖r-q‖:ℂ)^2 / 4) * ⟪wave ha 0 p m c,wave ha 0 p m c⟫_ℂ := by
      rw [L2.inner_def,L2.inner_def,← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [hw q,hw r,hw m] with x hq hr hm'
      rw [hq,hr,hm']
      exact bell_inner _ _ _ _
    _ = _ := by rw [hm,mul_one]

theorem wave_inner {a : ℝ} (ha : 0 < a) (b : ℝ) (p q r : R3) {c : ℂ} (hc : ‖c‖ = 1) :
    ⟪wave ha b p q c, wave ha b p r c⟫_ℂ = Complex.exp (-(↑‖r-q‖:ℂ)^2 / 4) := by
  let t := -b/a^2
  have ht : a^2*t+b = 0 := by unfold t; field_simp; ring
  have hmove (f g : H) : ⟪flow t f,flow t g⟫_ℂ = ⟪f,g⟫_ℂ := DimFlow.inner_flow t f g
  have hc' : ‖phase t p*c‖ = 1 := by rw [norm_mul,unit_phase,hc,mul_one]
  have hd : drift a t p r - drift a t p q = r-q := by unfold drift; abel
  rw [← hmove,flow_wave,flow_wave,ht,wave_inner_zero ha _ _ _ hc',hd]

end Strichartz.Free.Gauss
