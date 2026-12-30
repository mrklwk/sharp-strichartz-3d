module

public import Strichartz.SphGram
import all Strichartz.SphGram

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Angular diagonalization of the product kernel -/
noncomputable section
open Finset
namespace Strichartz.Free.Gauss.Zonal

structure Spherical (μ : SphereMean) (L : ℕ → ℕ → ℕ → ℚ) : Prop where
  repro (a b : ℕ) (x y : R3) : μ.m (harmonic a x * harmonic b y) =
    if a = b then sphWt a * harmonic a x y else 0
  expand (a b : ℕ) (x y : R3) : harmonic a x y * harmonic b x y =
    ∑ c ∈ range (a+b+1), (L a b c:ℝ) * (R x * R y)^((a+b-c)/2) * harmonic c x y
  vanish (a b c : ℕ) : a+b < c → L a b c = 0

variable {μ : SphereMean} {L : ℕ → ℕ → ℕ → ℚ} (h : Spherical μ L)
include h

theorem Spherical.once (a b c : ℕ) (x y : R3) :
    μ.m (harmonic c y * (harmonic a x * harmonic b x)) =
      R x^((a+b-c)/2) * ((L a b c:ℝ) * sphWt c * harmonic c y x) := by
  have he : harmonic c y * (harmonic a x * harmonic b x) =
      ∑ i ∈ range (a+b+1), ((L a b i:ℝ) * R x^((a+b-i)/2)) •
        U ((a+b-i)/2) (harmonic c y * harmonic i x) := by
    ext z
    simp only [Pi.mul_apply,h.expand a b,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [U,LinearMap.coe_mk,AddHom.coe_mk,Pi.mul_apply,mul_pow]
    ring
  rw [he,map_sum]
  simp only [map_smul,smul_eq_mul,μ.radial,h.repro]
  by_cases hc : c < a+b+1
  · rw [sum_eq_single_of_mem c (mem_range.mpr hc)]
    · rw [if_pos rfl]
      ring
    · intro i _ hi
      rw [if_neg (Ne.symm hi),mul_zero]
  · rw [h.vanish a b c (by omega),Rat.cast_zero,zero_mul,zero_mul,mul_zero]
    refine sum_eq_zero fun i hi => ?_
    rw [mem_range] at hi
    rw [if_neg (by omega : c ≠ i),mul_zero]

def hProd (a b : ℕ) (x : R3) := harmonic a x * harmonic b x

theorem Spherical.twice (a b c d : ℕ) (x y : R3) :
    μ.contract (hProd a b) (harmonic c x) (harmonic d y) =
    if c = d then (L a b c:ℝ) * sphWt c^2 * harmonic c x y else 0 := by
  unfold SphereMean.contract hProd
  have he : (fun w => harmonic c x w * μ.m (harmonic d y * (harmonic a w * harmonic b w))) =
      ((L a b d:ℝ) * sphWt d) • U ((a+b-d)/2) (harmonic c x * harmonic d y) := by
    ext w
    simp only [h.once,Pi.smul_apply,smul_eq_mul,U,LinearMap.coe_mk,AddHom.coe_mk,Pi.mul_apply]
    ring
  rw [he,map_smul,smul_eq_mul,μ.radial,h.repro]
  split
  · subst d; ring
  · exact mul_zero _

omit h in
theorem SphereMean.contract_sum {ι κ : Type} (μ : SphereMean) (K : R3 → V)
    (I : Finset ι) (J : Finset κ) (f : ι → V) (g : κ → V) (u : ι → ℝ) (v : κ → ℝ) :
    μ.contract K (∑ i ∈ I, u i • f i) (∑ j ∈ J, v j • g j) =
      ∑ i ∈ I, ∑ j ∈ J, u i * v j * μ.contract K (f i) (g j) := by
  have hi (x : R3) : μ.m ((∑ j ∈ J, v j • g j) * K x) =
      ∑ j ∈ J, v j * μ.m (g j * K x) := by
    simp only [sum_mul,smul_mul_assoc,map_sum,map_smul,smul_eq_mul]
  have he : (fun x => (∑ i ∈ I, u i • f i) x * μ.m ((∑ j ∈ J, v j • g j) * K x)) =
      ∑ i ∈ I, ∑ j ∈ J, (u i * v j) • (fun x => f i x * μ.m (g j * K x)) := by
    ext x
    simp only [hi,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,sum_mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  unfold contract
  rw [he]
  simp only [map_sum,map_smul,smul_eq_mul]

open Cost

def sphSeries (D : Finset Index) (w : Index → ℝ) (x : R3) : V :=
  ∑ c ∈ D, (w c * R x^c.1) • harmonic c.2 x

def sphRate (L : ℕ → ℕ → ℕ → ℚ) (a b c : Index) (w : ℝ) :=
  w^2 * (L a.2 b.2 c.2:ℝ) * sphWt c.2^2 / (beta a.1 a.2 * beta b.1 b.2 * beta c.1 c.2)

theorem Spherical.diagonal (a b : Index) (D : Finset Index)
    (hd : Set.InjOn Prod.snd (D : Set Index)) (w : Index → ℝ) (x y : R3) :
    μ.contract (hProd a.2 b.2) (sphSeries D w x) (sphSeries D w y) =
    (beta a.1 a.2 * beta b.1 b.2) *
      ∑ c ∈ D, sphRate L a b c (w c) * Z c.1 c.2 x y := by
  unfold sphSeries
  rw [SphereMean.contract_sum,mul_sum]
  refine sum_congr rfl fun c hc => ?_
  rw [sum_eq_single_of_mem c hc]
  · rw [h.twice,if_pos rfl,sphRate,Z_apply]
    have ha := beta_pos a.1 a.2
    have hb := beta_pos b.1 b.2
    have hh := beta_pos c.1 c.2
    field_simp
  · intro i hi hn
    rw [h.twice,if_neg (show c.2 ≠ i.2 from fun he => hn (hd hi hc he.symm)),mul_zero]

end Strichartz.Free.Gauss.Zonal
