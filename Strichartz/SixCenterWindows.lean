module

public import Strichartz.SixCenterShift
import all Strichartz.SixCenterShift
public import Strichartz.BasisShiftLow
import all Strichartz.BasisShiftLow

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # The Gaussian window and the three tangent windows on the plane

They are the ground state, the two first Cartesian Hermites and the
negative normalized trace of the second Cartesian Hermites. -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Six
open Gauss.Line.Fock

variable {a : ℂ} (ha : 0 < a.re)

def cart (ha : 0 < a.re) (i j : ℕ) :=
  Cube.separatedInput (Basis.shifted ha 0 i) (Basis.shifted ha 0 j)

private theorem cart_inner (i j m n : ℕ) :
    ⟪cart ha i j,cart ha m n⟫_ℂ =
      (if i = m then (1:ℂ) else 0) * (if j = n then (1:ℂ) else 0) := by
  rw [cart,cart,Gauss.Signed.plane_inner,orthonormal_iff_ite.mp (Basis.shifted ha 0).orthonormal,
    orthonormal_iff_ite.mp (Basis.shifted ha 0).orthonormal]

def windows (ha : 0 < a.re) : Fin 4 → PlaneH :=
  ![cart ha 0 0,cart ha 1 0,cart ha 0 1,
    (-(↑√2:ℂ)⁻¹) • (cart ha 2 0 + cart ha 0 2)]

private theorem sqrt_two_sq : (↑√2:ℂ)^2 = 2 := by
  exact_mod_cast sq_sqrt (by norm_num : (0:ℝ) ≤ 2)

theorem windows_orthonormal : Orthonormal ℂ (windows ha) := by
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [-inner_self_eq_norm_sq_to_K,windows,inner_smul_left,inner_smul_right,inner_add_left,inner_add_right,
      cart_inner,Complex.conj_ofReal]
  have hn : (↑√2:ℂ) ≠ 0 := by exact_mod_cast (show √2 ≠ 0 by positivity)
  field_simp
  linear_combination -sqrt_two_sq

private theorem zero_line :
    ∀ᵐ t : ℝ ∂volume, Basis.shifted ha 0 0 t =
      (↑‖Gauss.Line.Fock.packet ha 0‖:ℂ)⁻¹ * Complex.exp (-a*(t:ℂ)^2/2) := by
  rw [Basis.shifted_zero,unitPacket]
  filter_upwards [Lp.coeFn_smul (↑‖Gauss.Line.Fock.packet ha 0‖:ℂ)⁻¹ (Gauss.Line.Fock.packet ha 0),packet_ae ha 0]
    with t hx hy
  rw [hx,Pi.smul_apply,smul_eq_mul,hy,Gauss.Line.Fock.kernel,zero_mul,add_zero]

private theorem on_both {P : ℝ → Prop} (hP : ∀ᵐ x ∂volume, P x) :
    ∀ᵐ x : Plane₂ ∂volume, P x.ofLp.1 ∧ P x.ofLp.2 := by
  have hs : ∀ᵐ z ∂((volume : Measure ℝ).prod (volume : Measure ℝ)), P z.1 ∧ P z.2 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hP,
      Measure.quasiMeasurePreserving_snd.ae hP] with z hx hy
    exact ⟨hx,hy⟩
  exact Cube.split_preserving.quasiMeasurePreserving.ae hs

private theorem plane_sq (x : Plane₂) :
    (↑‖x‖:ℂ)^2 = (↑x.ofLp.1:ℂ)^2 + (↑x.ofLp.2:ℂ)^2 := by
  have h := WithLp.prod_norm_sq_eq_of_L2 x
  simp only [Real.norm_eq_abs,sq_abs] at h
  exact_mod_cast h

def gaussian (a : ℂ) (x : Plane₂) :=
  (↑√(a.re/π):ℂ) * Complex.exp (-a*(↑‖x‖:ℂ)^2/2)

theorem windows_zero :
    ∀ᵐ x ∂volume, windows ha 0 x = gaussian a x := by
  have hh : (↑‖Gauss.Line.Fock.packet ha 0‖:ℂ)⁻¹ * (↑‖Gauss.Line.Fock.packet ha 0‖:ℂ)⁻¹ = (↑√(a.re/π):ℂ) := by
    rw [← mul_inv,← sq,← Complex.ofReal_pow,packet_sq,Complex.zero_re,zero_pow (by decide : 2 ≠ 0),
      mul_zero,Real.exp_zero,one_mul,Gauss.Line.Fock.mass,← Complex.ofReal_inv,← Real.sqrt_inv,inv_div]
  change ∀ᵐ x ∂volume, cart ha 0 0 x = gaussian a x
  filter_upwards [on_both (zero_line ha),Cube.factor_ae (Basis.shifted ha 0 0)
      (Basis.shifted ha 0 0)] with x h₀ hx
  rw [cart,hx,h₀.1,h₀.2,mul_mul_mul_comm,hh,← Complex.exp_add,gaussian,plane_sq]
  congr 2
  ring


private theorem radial_formula (ha : 0 < a.re) (x : Plane₂) (u v : ℂ) :
    (-(↑√2:ℂ)⁻¹) *
      ((u * (((↑(Gauss.Line.Fock.scale a):ℂ)*↑x.ofLp.1)^2-1) / ↑√2)*v +
        u*(v * (((↑(Gauss.Line.Fock.scale a):ℂ)*↑x.ofLp.2)^2-1) / ↑√2)) =
    (1-(↑a.re:ℂ)*(↑‖x‖:ℂ)^2) * (u*v) := by
  have h : (↑(Gauss.Line.Fock.scale a):ℂ)^2 = 2 * (↑a.re:ℂ) := by exact_mod_cast scale_sq ha
  have hn : (↑√2:ℂ) ≠ 0 := by exact_mod_cast (show √2 ≠ 0 by positivity)
  rw [plane_sq,mul_pow,mul_pow,h]
  field_simp
  rw [sqrt_two_sq]
  ring

private theorem cart_ae (i j : ℕ) : ∀ᵐ x ∂volume,
    cart ha i j x = Basis.shifted ha 0 i x.ofLp.1 * Basis.shifted ha 0 j x.ofLp.2 :=
  Cube.factor_ae _ _

theorem windows_tangent : ∀ᵐ x : Plane₂ ∂volume,
    windows ha 1 x = ↑(Gauss.Line.Fock.scale a*x.ofLp.1) * windows ha 0 x ∧
    windows ha 2 x = ↑(Gauss.Line.Fock.scale a*x.ofLp.2) * windows ha 0 x ∧
    windows ha 3 x = (1-(↑a.re:ℂ)*(↑‖x‖:ℂ)^2) * windows ha 0 x := by
  have hh := Basis.shifted_low ha 0
  simp only [Gauss.Signed.Low,map_zero,add_zero,sub_zero] at hh
  filter_upwards [on_both hh,cart_ae ha 0 0,cart_ae ha 1 0,cart_ae ha 0 1,
      cart_ae ha 2 0,cart_ae ha 0 2,Lp.coeFn_add (cart ha 2 0) (cart ha 0 2),
      Lp.coeFn_smul (-(↑√2:ℂ)⁻¹) (cart ha 2 0 + cart ha 0 2)]
    with x hx h₀ h₁ h₂ h₃ h₄ hadd hsm
  change cart ha 1 0 x = ↑(Gauss.Line.Fock.scale a*x.ofLp.1) * cart ha 0 0 x ∧
    cart ha 0 1 x = ↑(Gauss.Line.Fock.scale a*x.ofLp.2) * cart ha 0 0 x ∧
    ((-(↑√2:ℂ)⁻¹) • (cart ha 2 0 + cart ha 0 2)) x =
      (1-(↑a.re:ℂ)*(↑‖x‖:ℂ)^2)*cart ha 0 0 x
  rw [hsm,Pi.smul_apply,smul_eq_mul,hadd,Pi.add_apply,h₀,h₁,h₂,h₃,h₄,
    hx.1.1,hx.1.2,hx.2.1,hx.2.2,Complex.ofReal_mul,Complex.ofReal_mul]
  exact ⟨by ring,by ring,radial_formula ha x _ _⟩

end Strichartz.Free.Six
