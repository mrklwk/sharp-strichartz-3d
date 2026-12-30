module

public import Strichartz.BasisLineGram
import all Strichartz.BasisLineGram

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! A change of center in the generating family of line Hermites.
Factoring out its scalar at the origin reduces the kernel identity to the
unshifted Gram formula and the unit norm of the new ground state. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Gauss.Line.Fock.Basis

variable {a : ℂ} (ha : 0 < a.re)

def shift (ha : 0 < a.re) (c z : ℂ) : LineH :=
  Complex.exp (-z^2/2 - (c + conj c)*z) • ((↑‖packet ha c‖:ℂ)⁻¹ • packet ha (c+z))

theorem shift_zero (c : ℂ) : shift ha c 0 = unitPacket ha c := by
  simp [shift,unitPacket]

private def phase (ha : 0 < a.re) (c : ℂ) :=
  Complex.exp (c^2/2) * (↑‖packet ha 0‖:ℂ) / (↑‖packet ha c‖:ℂ)

private theorem shift_gen (c z : ℂ) :
    shift ha c z = (phase ha c * Complex.exp (-(conj c * z))) • gen ha (c+z) := by
  have hn : (↑‖packet ha 0‖:ℂ) ≠ 0 := by exact_mod_cast packet_ne ha 0
  have hm : (↑‖packet ha c‖:ℂ) ≠ 0 := by exact_mod_cast packet_ne ha c
  rw [shift,gen,phase,smul_smul,smul_smul]
  congr 1
  field_simp
  simp only [← Complex.exp_add]
  congr 1
  ring

theorem shift_gram (c z w : ℂ) :
    ⟪shift ha c z,shift ha c w⟫_ℂ = Complex.exp (conj z * w) := by
  have h : ⟪shift ha c 0,shift ha c 0⟫_ℂ = 1 := by
    rw [shift_zero,inner_self_eq_norm_sq_to_K,(unit_width ha c).1]
    simp
  rw [shift_gen,inner_smul_left,inner_smul_right,gram] at h
  simp only [add_zero,mul_zero,neg_zero,Complex.exp_zero,mul_one] at h
  rw [shift_gen,shift_gen,inner_smul_left,inner_smul_right,gram,
    map_mul,← Complex.exp_conj,map_neg,map_mul,starRingEnd_self_apply,map_add]
  calc
    _ = (conj (phase ha c) * (phase ha c * Complex.exp (conj c * c))) *
        Complex.exp (conj z * w) := by
      rw [mul_mul_mul_comm,← mul_assoc _ (phase ha c),mul_assoc,mul_assoc]
      simp only [mul_assoc,← Complex.exp_add]
      congr 3
      ring
    _ = _ := by rw [h,one_mul]

theorem shift_total (c : ℂ) (v : LineH) (hv : ∀ z, ⟪v,shift ha c z⟫_ℂ = 0) : v = 0 := by
  apply total ha
  intro w
  have h := hv (w-c)
  rw [shift_gen,add_sub_cancel,inner_smul_right] at h
  have hn : (↑‖packet ha 0‖:ℂ) ≠ 0 := by exact_mod_cast packet_ne ha 0
  have hm : (↑‖packet ha c‖:ℂ) ≠ 0 := by exact_mod_cast packet_ne ha c
  exact (mul_eq_zero.mp h).resolve_left
    (mul_ne_zero (div_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) hn) hm)
      (Complex.exp_ne_zero _))

theorem shift_ae (c z : ℂ) : ∀ᵐ x : ℝ ∂volume, shift ha c z x =
    shift ha c 0 x * Complex.exp (((↑(scale a):ℂ) * ↑x - (c + conj c))*z - z^2/2) := by
  rw [shift_zero,unitPacket,shift,smul_smul]
  filter_upwards [Lp.coeFn_smul (Complex.exp (-z^2/2 - (c + conj c)*z) *
      (↑‖packet ha c‖:ℂ)⁻¹) (packet ha (c+z)),Lp.coeFn_smul (↑‖packet ha c‖:ℂ)⁻¹ (packet ha c),
      packet_ae ha (c+z),packet_ae ha c] with x hz h₀ hx hy
  rw [hz,h₀,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,hx,hy,kernel,kernel,
    mul_comm (Complex.exp _) (_⁻¹),mul_assoc (_⁻¹),mul_assoc (_⁻¹),← Complex.exp_add,
    ← Complex.exp_add]
  congr 2
  push_cast
  ring

end Strichartz.Free.Gauss.Line.Fock.Basis
