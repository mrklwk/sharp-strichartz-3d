module

public import Strichartz.SixPush
import all Strichartz.SixPush

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Weighted radial sums

The sum of independent radial variables has the law obtained by adding
the numbers of relative planes. Tilting the first variable by a monomial
adds further planes, with an explicit normalization factor. -/
noncomputable section
open MeasureTheory Real Set
open scoped ENNReal
namespace Strichartz.Free.Stability.Six
open Strichartz.Free.Six.Radial

theorem law_add (n j : ℕ) :
    MeasurePreserving (fun z : ℝ × ℝ => z.1+z.2) ((law j).prod (law n)) (law (n+1+j)) := by
  induction j with
  | zero => exact law_sum n
  | succ j ih =>
    have hl := (law_sum j).prod (MeasurePreserving.id (law n))
    have hr := (law_sum (n+1+j)).comp
      (((MeasurePreserving.id (law 0)).prod ih).comp
        (measurePreserving_prodAssoc (law 0) (law j) (law n)))
    have hu : MeasurePreserving
        ((fun z : ℝ × ℝ => z.1+z.2) ∘ Prod.map (fun z : ℝ × ℝ => z.1+z.2) id)
        (((law 0).prod (law j)).prod (law n)) (law (n+1+j+1)) := by
      change MeasurePreserving (fun x : (ℝ × ℝ) × ℝ => x.1.1 + x.1.2 + x.2) _ _
      simp only [add_assoc (G := ℝ)]
      exact hr
    have hv := hu.map_of_comp (by fun_prop) hl.measurable
    rwa [hl.map_eq] at hv

def betaWeight (n j : ℕ) (s : ℝ) := (2*s)^j / (((n+j).choose j):ℝ)

theorem betaWeight_measurable (n j : ℕ) : Measurable (betaWeight n j) := by
  unfold betaWeight
  fun_prop

theorem betaWeight_nonneg (n j : ℕ) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ betaWeight n j s := by
  unfold betaWeight
  positivity

theorem rho_mul_weight (n j : ℕ) (s : ℝ) :
    rho n s * betaWeight n j s = ((j.factorial:ℝ)/π^j) * rho (n+j) s := by
  have h : ((n+j).factorial:ℝ) = ((n+j).choose j:ℝ) * j.factorial * n.factorial := by
    have he := Nat.choose_mul_factorial_mul_factorial (show j ≤ n+j by omega)
    rw [Nat.add_sub_cancel] at he
    exact_mod_cast he.symm
  have hp : 0 < ((n+j).choose j:ℝ) := by
    exact_mod_cast Nat.choose_pos (show j ≤ n+j by omega)
  rw [rho,betaWeight,rho,h,show n+j+1 = n+1+j by omega,pow_add (2*π) (n+1) j,
    pow_add s n j,mul_pow (2:ℝ) s j,mul_pow (2:ℝ) π j]
  field_simp

theorem law_weight (n j : ℕ) :
    (law n).withDensity (fun s => ENNReal.ofReal (betaWeight n j s)) =
      ENNReal.ofReal ((j.factorial:ℝ)/π^j) • law (n+j) := by
  rw [law,law,← withDensity_mul halfLine (rho_continuous _).measurable.ennreal_ofReal
    (betaWeight_measurable _ _).ennreal_ofReal,
    ← withDensity_smul _ (rho_continuous _).measurable.ennreal_ofReal]
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  rw [Pi.mul_apply,Pi.smul_apply,smul_eq_mul,← ENNReal.ofReal_mul (rho_pos n hs).le,
    ← ENNReal.ofReal_mul (by positivity),rho_mul_weight]

end Strichartz.Free.Stability.Six
