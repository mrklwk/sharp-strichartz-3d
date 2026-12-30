module

public import Strichartz.SphDiagonal
import all Strichartz.SphDiagonal

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Complex coefficients and radial weights in the angular estimate -/
noncomputable section
open Finset
open scoped ComplexConjugate
namespace Strichartz.Free.Gauss.Zonal
open Cost

def sphMass (S : Finset R3) (z : R3 → ℂ) (a : Index) :=
  bracket S z S z (Z a.1 a.2)

theorem sphMass_raw (S : Finset R3) (z : R3 → ℂ) (a : Index) :
    sphMass S z a = raw S z a := by
  simp only [sphMass,bracket,LinearMap.coe_mk,AddHom.coe_mk,raw,weight,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by simp [Complex.mul_re,add_mul]

theorem sphMass_conj (S : Finset R3) (z : R3 → ℂ) (a : Index) :
    sphMass S (fun x => conj (z x)) a = sphMass S z a := by
  simp [sphMass,bracket,Complex.mul_re]

theorem sphMass_nn (S : Finset R3) (z : R3 → ℂ) (a : Index) :
    0 ≤ sphMass S z a := (gramZ _ _).nn S z

theorem sphMass_complex (S : Finset R3) (z : R3 → ℂ) (a : Index) :
    (∑ x ∈ S, ∑ y ∈ S, conj (z x)*z y*(Z a.1 a.2 x y:ℂ)) = ↑(sphMass S z a) := by
  apply Complex.ext
  · simp [sphMass,bracket,Complex.re_sum]
  · rw [Complex.ofReal_im]
    have hc (x y : R3) : Z a.1 a.2 x y = Z a.1 a.2 y x := by
      rw [Z_apply,Z_apply,harmonic_comm]; ring
    set f := fun x y => conj (z x)*z y*(Z a.1 a.2 x y:ℂ)
    have he : (∑ x ∈ S, ∑ y ∈ S, f x y) = conj (∑ x ∈ S, ∑ y ∈ S, f x y) := by
      simp only [map_sum]
      rw [sum_comm]
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      simp only [f,map_mul,Complex.conj_ofReal,starRingEnd_self_apply,hc y x]
      ring
    have h := congrArg Complex.im he
    rw [Complex.conj_im] at h
    linarith only [h]

def sphPair (a b : Index) (u v : R3 → ℂ) (p : Pair) : ℂ :=
  u p.1 * v p.2 * (R p.1^a.1 * R p.2^b.1 : ℝ)

def angularPair (a b : Index) (p q : Pair) :=
  harmonic a.2 p.1 q.1 * harmonic b.2 p.2 q.2

theorem sphPair_mass (S : Finset R3) (u v : R3 → ℂ) (a b : Index) :
    (beta a.1 a.2 * beta b.1 b.2) *
      bracket (S ×ˢ S) (sphPair a b u v) (S ×ˢ S) (sphPair a b u v) (angularPair a b) =
    sphMass S u a * sphMass S v b := by
  have hh := congrArg Complex.re (congrArg₂ (· * ·) (sphMass_complex S u a) (sphMass_complex S v b))
  rw [← Complex.ofReal_mul,Complex.ofReal_re] at hh
  refine Eq.trans ?_ hh
  simp only [bracket,LinearMap.coe_mk,AddHom.coe_mk,sum_product,sphPair,angularPair,
    sum_mul_sum,Complex.re_sum]
  simp only [mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ =>
    sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  simp only [map_mul,Complex.conj_ofReal,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Z_apply]
  ring

end Strichartz.Free.Gauss.Zonal
