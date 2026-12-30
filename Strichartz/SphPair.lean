module

public import Strichartz.SphEnergy
import all Strichartz.SphEnergy
public import Strichartz.SphRadial
import all Strichartz.SphRadial

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # The cubic estimate with two fixed input modes -/
noncomputable section
open Finset
open scoped ComplexConjugate
namespace Strichartz.Free.Gauss.Zonal
open Cost

variable (μ : SphereMean) (S : Finset R3) (u v z : R3 → ℂ)

def value3 (a b c : Index) :=
  ∑ r ∈ S, ∑ x ∈ S, ∑ y ∈ S, (u x * v y * z r).re * sphAtom μ a b c x y r

def sphFactor (a b : Index) (c : Index) := (cubicQ a b c:ℝ)

def sphOut (a b : Index) (D : Finset Index) (r : R3) (p : Pair) :=
  μ.m (fun t => sphSeries D (sphFactor a b) r t * angularPair a b (t,t) p)

theorem sphOut_apply (a b : Index) (D : Finset Index) (r x y : R3) :
    R x^a.1 * R y^b.1 * sphOut μ a b D r (x,y) =
      ∑ c ∈ D, sphAtom μ a b c x y r := by
  have he : (fun t => sphSeries D (sphFactor a b) r t * angularPair a b (t,t) (x,y)) =
      ∑ c ∈ D, (sphFactor a b c * R r^c.1) •
        (harmonic a.2 x * harmonic b.2 y * harmonic c.2 r) := by
    ext t
    simp only [sphSeries,angularPair,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,
      sum_mul,harmonic_comm a.2 t x,harmonic_comm b.2 t y]
    exact sum_congr rfl fun _ _ => by ring
  rw [sphOut,he,map_sum,mul_sum]
  refine sum_congr rfl fun _ _ => ?_
  rw [map_smul,smul_eq_mul,sphFactor,sphAtom,sphTriple]
  ring

theorem sphOut_value (a b : Index) (D : Finset Index) :
    bracket S (fun r => conj (z r)) (S ×ˢ S) (sphPair a b u v) (sphOut μ a b D) =
      ∑ c ∈ D, value3 μ S u v z a b c := by
  simp only [bracket,LinearMap.coe_mk,AddHom.coe_mk,starRingEnd_self_apply,
    sum_product,sphPair,value3]
  rw [sum_comm (s := D)]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_comm (s := D)]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm (s := D)]
  refine sum_congr rfl fun y _ => ?_
  rw [← mul_sum,← sphOut_apply,mul_comm (z r),mul_right_comm (u x*v y)]
  rw [Complex.mul_re _ (↑(R x^a.1 * R y^b.1):ℂ),Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero,mul_assoc]

theorem sphOut_energy {L : ℕ → ℕ → ℕ → ℚ} (h : Spherical μ L)
    (a b : Index) (D : Finset Index) (hd : Set.InjOn Prod.snd (D : Set Index)) :
    bracket S (fun r => conj (z r)) S (fun r => conj (z r))
      (fun x y => μ.contract (hProd a.2 b.2)
        (sphSeries D (sphFactor a b) x) (sphSeries D (sphFactor a b) y)) =
    (beta a.1 a.2 * beta b.1 b.2) *
      ∑ c ∈ D, sphRate L a b c (sphFactor a b c) * sphMass S z c := by
  have he : (fun x y => μ.contract (hProd a.2 b.2)
        (sphSeries D (sphFactor a b) x) (sphSeries D (sphFactor a b) y)) =
      (beta a.1 a.2 * beta b.1 b.2) •
        ∑ c ∈ D, sphRate L a b c (sphFactor a b c) • Z c.1 c.2 := by
    ext x y
    simp only [Pi.smul_apply,smul_eq_mul,Finset.sum_apply,h.diagonal a b D hd]
  rw [he,map_smul,smul_eq_mul,map_sum]
  congr 1
  refine sum_congr rfl fun c _ => ?_
  rw [map_smul,smul_eq_mul,← sphMass_conj S z c]
  rfl

theorem sph_pair_bound {L : ℕ → ℕ → ℕ → ℚ} (h : Spherical μ L)
    (a b : Index) (D : Finset Index) (hd : Set.InjOn Prod.snd (D : Set Index)) :
    (∑ c ∈ D, value3 μ S u v z a b c)^2 ≤
    (∑ c ∈ D, sphRate L a b c (sphFactor a b c) * sphMass S z c) *
      (sphMass S u a * sphMass S v b) := by
  have hg : Gram (angularPair a b) :=
    (gramH a.2).prod (gramH b.2) Prod.fst Prod.snd
  have le := hg.functional μ S (fun r => conj (z r)) (S ×ˢ S) (sphPair a b u v)
    (fun t => (t,t)) (sphSeries D (sphFactor a b))
  rw [← sphOut_value]
  refine le.trans_eq ?_
  rw [← sphPair_mass,mul_left_comm,← mul_assoc,← sphOut_energy μ S z h a b D hd]
  rfl

end Strichartz.Free.Gauss.Zonal
