module

public import Strichartz.SphRadial
import all Strichartz.SphRadial

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Radial averaging and the angular expansion of a packet

The harmonic decomposition contains factors `(R y)^k`. These can be
dropped at unit directions or inside a spherical average. We retain
the radial variable `t` throughout the angular computation. -/
noncomputable section
open Finset
namespace Strichartz.Free.Gauss.Zonal
open Cost

open Polynomial in
/-- A linear extension of the prescribed moments from polynomials to
all functions of one real variable. -/
def radialMean : RadialMean where
  m := ((Finsupp.linearCombination ℝ radMoment).comp
    (AddMonoidAlgebra.coeffLinearEquiv ℝ).toLinearMap).comp recover.choose
  power d := by
    have h : recover.choose (fun t : ℝ => t^d) = X^d := by
      rw [show (fun t : ℝ => t^d) = realize (X^d) by ext t; simp [realize]]
      change (recover.choose ∘ₗ realize) (X^d) = _
      rw [recover.choose_spec]
      rfl
    simp only [LinearMap.comp_apply,h]
    change Finsupp.linearCombination ℝ radMoment (X^d : ℝ[X]).coeff = _
    rw [X_pow_eq_monomial]
    change Finsupp.linearCombination ℝ radMoment (Finsupp.single d (1:ℝ)) = _
    rw [Finsupp.linearCombination_single,one_smul]

theorem momentQ_cast (d : ℕ) : (momentQ d:ℝ) = radMoment d := by
  unfold momentQ radMoment
  split <;> push_cast <;> rfl

private theorem power_three (ν : RadialMean) (r s q : ℚ) (i j k : ℕ) :
    ν.m (((r:ℝ) • (fun t : ℝ => t^i)) * ((s:ℝ) • (fun t : ℝ => t^j)) *
      ((q:ℝ) • (fun t : ℝ => t^k))) = (↑(r*s*q*momentQ (i+j+k)):ℝ) := by
  rw [show ((r:ℝ) • (fun t : ℝ => t^i)) * ((s:ℝ) • (fun t : ℝ => t^j)) *
      ((q:ℝ) • (fun t : ℝ => t^k)) = ((r:ℝ)*s*q) • (fun t : ℝ => t^(i+j+k)) by
        ext t
        simp only [Pi.mul_apply,Pi.smul_apply,smul_eq_mul,pow_add]
        ring]
  simp only [map_smul,ν.power,smul_eq_mul,Rat.cast_mul,momentQ_cast]

theorem radial_three (ν : RadialMean) (a b c : Index) :
    ν.m (radialFn a * radialFn b * radialFn c) = (cubicQ a b c:ℝ) := by
  rw [radialFn,radialFn,radialFn,sum_mul_sum,sum_mul]
  simp only [cubicQ,sum_mul_sum,map_sum,Rat.cast_sum,power_three]

theorem expect_modes (μ : SphereMean) (ν : RadialMean) (a b c : Index) (x y z : R3) :
    expectation μ ν (shellMode a x * shellMode b y * shellMode c z) =
      sphAtom μ a b c x y z := by
  have h : (fun t => μ.m ((shellMode a x * shellMode b y * shellMode c z) t)) =
      (R x^a.1 * R y^b.1 * R z^c.1 * sphTriple μ a.2 b.2 c.2 x y z) •
        (radialFn a * radialFn b * radialFn c) := by
    ext t
    simp only [shellMode,Pi.mul_apply,Pi.smul_apply,smul_mul_assoc,mul_smul_comm,map_smul,
      sphTriple,smul_eq_mul]
    ring
  change ν.m (fun t => μ.m ((shellMode a x * shellMode b y * shellMode c z) t)) = _
  rw [h,map_smul,radial_three,smul_eq_mul,sphAtom]
  ring

/-- The change of indices (heat order j, trace order k) ↦ (radial order
j+k, trace order k). -/
private theorem triangular_sum (d : ℕ) (f g : ℕ → ℕ → ℝ)
    (h : ∀ j k, 2*(j+k) ≤ d → f j k = g (j+k) k) :
    (∑ j ∈ range (d/2+1), ∑ k ∈ range ((d-2*j)/2+1), f j k) =
      ∑ n ∈ range (d/2+1), ∑ k ∈ range (n+1), g n k := by
  rw [sum_sigma',sum_sigma']
  refine sum_nbij' (fun p => ⟨p.1+p.2,p.2⟩) (fun p => ⟨p.1-p.2,p.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨j,k⟩ hmem
    simp only [mem_sigma,mem_range] at hmem ⊢
    omega
  · rintro ⟨n,k⟩ hmem
    simp only [mem_sigma,mem_range] at hmem ⊢
    omega
  · rintro ⟨j,k⟩ _
    simp
  · rintro ⟨n,k⟩ hmem
    simp only [mem_sigma,mem_range] at hmem
    simp [Nat.sub_add_cancel (show k ≤ n by omega)]
  · rintro ⟨j,k⟩ hmem
    simp only [mem_sigma,mem_range] at hmem
    exact h j k (by omega)

private theorem packet_under (L : V →ₗ[ℝ] ℝ) (hL : ∀ k f, L (U k f) = L f)
    (d : ℕ) (x : R3) (t : ℝ) :
    L (packet d x (R x) t) = L ((∑ a ∈ level d, shellMode a x) t) := by
  rw [level,sum_image (by intro i _ j _ h; exact congrArg Prod.fst h)]
  simp only [packet,Finset.sum_apply,Pi.smul_apply,expand,Z,shellMode,radialFn,
    map_sum,map_smul,hL,smul_eq_mul,mul_sum,sum_mul]
  apply triangular_sum d
  intro j k hjk
  rw [show d-2*j-2*k = d-2*(j+k) by omega,
    show 2*k+(d-2*(j+k)) = d-2*j by omega]
  simp only [radialQ,Nat.add_sub_cancel,Rat.cast_mul,Rat.cast_div,Rat.cast_pow,Rat.cast_natCast,
    Rat.cast_neg,Rat.cast_one,Rat.cast_ofNat,RatTest.scale_real]
  rw [show -R x/4 = (-1/4:ℝ)*R x by ring,mul_pow,pow_add (R x)]
  ring

/-- Pointwise expansion of a packet at a unit direction. -/
theorem packet_level (d : ℕ) (x : R3) (t : ℝ) (y : R3) (hy : R y = 1) :
    packet d x (R x) t y = (∑ a ∈ level d, shellMode a x) t y := by
  apply packet_under (LinearMap.proj y : V →ₗ[ℝ] ℝ) _ d x t
  intro k f
  change R y^k * f y = f y
  rw [hy,one_pow,one_mul]

theorem expect_packet (μ : SphereMean) (ν : RadialMean) (d : ℕ) (x : R3) (F : Shell) :
    expectation μ ν (packet d x (R x) * F) =
      expectation μ ν ((∑ a ∈ level d, shellMode a x) * F) := by
  change ν.m (fun t => μ.m (packet d x (R x) t * F t)) =
    ν.m (fun t => μ.m ((∑ a ∈ level d, shellMode a x) t * F t))
  refine congrArg ν.m (funext fun t => ?_)
  apply packet_under (μ.m.comp (LinearMap.mulRight ℝ (F t))) _ d x t
  intro k f
  change μ.m (U k f * F t) = μ.m (f * F t)
  rw [show U k f * F t = U k (f * F t) by ext y; exact mul_assoc _ _ _,μ.radial]

theorem expect_packet_three (μ : SphereMean) (ν : RadialMean) (i j k : ℕ) (x y z : R3) :
    expectation μ ν (packet i x (R x) * packet j y (R y) * packet k z (R z)) =
      ∑ a ∈ level i, ∑ b ∈ level j, ∑ c ∈ level k, sphAtom μ a b c x y z := by
  rw [mul_assoc,expect_packet,mul_left_comm,expect_packet,
    ← mul_assoc,mul_comm _ (packet k z _),expect_packet,mul_comm _ (_ * _),mul_comm
      (∑ b ∈ level j, shellMode b y) _,sum_mul_sum,sum_mul]
  simp only [sum_mul_sum,map_sum,expect_modes]

end Strichartz.Free.Gauss.Zonal
