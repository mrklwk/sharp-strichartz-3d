module

public import Strichartz.RadialScalar30Squares
import all Strichartz.RadialScalar30Squares

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! A finite error-norm comparison after exact summation of the pure
Gaussian square. Only orders two through eighteen remain in the finite
sum; the rest is controlled by the proved geometric bound. -/
noncomputable section
open Real
namespace Strichartz.Free.Stability.SixProbe.RadialScalar30

def remainder (r z k U : ℝ) : ℝ :=
  U^2*r^38/(19^2*π^2*(1-r^2))+2*k*U*(r*z)^19/(19*π*(1-r*z))

theorem finite_remainder {f g c : ℕ → ℝ} {r z k U G : ℝ}
    (hr : 0≤r) (hr' : r<1) (hz : 0≤z) (hz' : z≤1) (hk : 0≤k) (hU : 0≤U)
    (hf : ∀n,|f (n+19)|≤U/(19*π)*r^(n+19))
    (hg : ∀n,|g (n+19)|≤k*z^(n+19))
    (hc : ∀n,0≤c (n+19) ∧ c (n+19)≤1)
    (hs : Summable (fun n => c (n+2)*(f (n+2)+g (n+2))^2))
    (hp : HasSum (fun n => c (n+2)*g (n+2)^2) G) :
    (∑' n : ℕ,c (n+2)*(f (n+2)+g (n+2))^2) ≤
      G+(∑ n ∈ Finset.range 17,c (n+2)*(f (n+2)^2+2*f (n+2)*g (n+2)))+
        remainder r z k U := by
  let h : ℕ → ℝ := fun n => c (n+2)*(f (n+2)^2+2*f (n+2)*g (n+2))
  have hh : HasSum h ((∑' n : ℕ,c (n+2)*(f (n+2)+g (n+2))^2)-G) := by
    refine (hs.hasSum.sub hp).congr_fun fun n => ?_
    dsimp only [h]
    ring
  have ht : Summable (fun n => h (n+17)) := (summable_nat_add_iff 17).mpr hh.summable
  have hbound := ArcBounds.high_orders (f:=fun n => f (n+19))
    (g:=fun n => g (n+19)) (c:=fun n => c (n+19)) hr hr' hz hz' hk hU hf hg hc
    (by simpa only [h,show ∀n : ℕ,n+17+2=n+19 from fun _ => by omega] using ht.hasSum)
  have he := hh.summable.sum_add_tsum_nat_add 17
  rw [hh.tsum_eq] at he
  change (∑ n ∈ Finset.range 17,h n)+(∑' n : ℕ,h (n+17))=_ at he
  change (∑' n : ℕ,h (n+17))≤remainder r z k U at hbound
  change _≤G+(∑ n ∈ Finset.range 17,h n)+remainder r z k U
  linarith only [he,hbound]

theorem arc_coefficient_high (φ : ℝ) (n : ℕ) :
    |(ArcBounds.arcCoefficient φ (n+19)).re|≤1/(19*π) := by
  apply (Complex.abs_re_le_norm _).trans
  apply (ArcBounds.arcCoefficient_bound φ (by omega : 0<n+19)).trans
  apply one_div_le_one_div_of_le (by positivity : 0<19*π)
  have hn : (19:ℝ)≤(n+19:ℕ) := by exact_mod_cast (by omega : 19≤n+19)
  nlinarith [pi_pos]

theorem weighted_arc_high {U V r q : ℝ} (hU : 0≤U) (hV : 0≤V)
    (hr : 0≤r) (hq : 0≤q) (hqr : q≤r) (φ : ℝ) (n : ℕ) :
    |(U*r^(n+19)+V*q^(n+19))*(ArcBounds.arcCoefficient φ (n+19)).re|≤
      (U+V)/(19*π)*r^(n+19) := by
  have hqpow := pow_le_pow_left₀ hq hqr (n+19)
  rw [abs_mul,abs_of_nonneg (by positivity : 0≤U*r^(n+19)+V*q^(n+19))]
  calc
    _ ≤ (U*r^(n+19)+V*q^(n+19))*(1/(19*π)) :=
      mul_le_mul_of_nonneg_left (arc_coefficient_high φ n) (by positivity)
    _ ≤ (U*r^(n+19)+V*r^(n+19))*(1/(19*π)) :=
      mul_le_mul_of_nonneg_right (add_le_add le_rfl (mul_le_mul_of_nonneg_left hqpow hV))
        (by positivity)
    _ = _ := by ring

theorem multiplier_high {k W z : ℝ} (hk : 0≤k) (hW : 0≤W) (hW' : W≤1) (n : ℕ) :
    |k*W*z^(n+19)|≤k*|z|^(n+19) := by
  rw [abs_mul,abs_mul,abs_of_nonneg hk,abs_of_nonneg hW,abs_pow]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hk hW') (by positivity)

end Strichartz.Free.Stability.SixProbe.RadialScalar30
