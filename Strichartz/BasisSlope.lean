module

public import Strichartz.BasisShift
import all Strichartz.BasisShift
public import Strichartz.BasisLineMap
import all Strichartz.BasisLineMap

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Identification of the first two coefficients of the generating
family by differences in L² and pointwise differences. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Gauss.Line.Fock.Basis

theorem identify {f : ℂ → LineH} {g : LineH} {u : ℂ → ℝ → ℂ} {v : ℝ → ℂ}
    (hf : Tendsto f (𝓝[≠] 0) (𝓝 g))
    (hu : ∀ t, ∀ᵐ x : ℝ ∂volume, f t x = u t x)
    (hv : ∀ x, Tendsto (fun t => u t x) (𝓝[≠] 0) (𝓝 (v x))) :
    ∀ᵐ x : ℝ ∂volume, g x = v x := by
  obtain ⟨t,ht⟩ := exists_seq_tendsto (𝓝[≠] (0:ℂ))
  obtain ⟨k,hk,h⟩ := (tendstoInMeasure_of_tendsto_Lp (hf.comp ht)).exists_seq_tendsto_ae
  filter_upwards [h,ae_all_iff.mpr (fun i => hu (t (k i)))] with x hx he
  refine tendsto_nhds_unique hx (((hv x).comp (ht.comp hk.tendsto_atTop)).congr ?_)
  exact fun i => (he i).symm

def wave (u t : ℂ) := Complex.exp (u*t-t^2/2)

theorem linear (u : ℂ) :
    Tendsto (fun t : ℂ => t⁻¹ * (Complex.exp (u*t)-1)) (𝓝[≠] 0) (𝓝 u) := by
  simpa using hasDerivAt_iff_tendsto_slope_zero.mp
    (((hasDerivAt_id' (0:ℂ)).const_mul u).cexp)

theorem wave_first (u : ℂ) :
    Tendsto (fun t : ℂ => t⁻¹ * (wave u t-1)) (𝓝[≠] 0) (𝓝 u) := by
  have h := hasDerivAt_id' (0:ℂ)
  simpa [wave] using hasDerivAt_iff_tendsto_slope_zero.mp
    (((h.const_mul u).sub ((h.pow 2).div_const 2)).cexp)

theorem wave_second (u : ℂ) :
    Tendsto (fun t : ℂ => (t^2)⁻¹ * (wave u t + wave u (-t) - 2))
      (𝓝[≠] 0) (𝓝 (u^2-1)) := by
  have h : Tendsto (fun t : ℂ => t^2) (𝓝[≠] 0) (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨by simpa [Pi.pow_def] using (tendsto_nhdsWithin_of_tendsto_nhds
      (s := ({(0:ℂ)}ᶜ)) ((continuousAt_id (x := (0:ℂ))).pow 2)), ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht using pow_ne_zero 2 ht
  have he : Tendsto (fun t : ℂ => Complex.exp ((-1/2)*t^2)) (𝓝[≠] 0) (𝓝 1) := by
    have ht := (tendsto_nhdsWithin_iff.mp h).1
    simpa using (ht.const_mul (-1/2)).cexp
  have hd := (((linear (-1/2)).comp h).const_mul 2).sub
    ((he.mul (linear u)).mul (linear (-u)))
  rw [show (2:ℂ)*(-1/2) - 1*u*(-u) = u^2-1 by ring] at hd
  refine hd.congr (fun t => ?_)
  have hp := Complex.exp_add (u*t) (-u*t)
  rw [show u*t + -u*t = 0 by ring,Complex.exp_zero] at hp
  dsimp only [Function.comp_apply,wave]
  rw [show u*t-t^2/2 = (-1/2)*t^2+u*t by ring,
    show u*(-t)-(-t)^2/2 = (-1/2)*t^2+ -u*t by ring,
    Complex.exp_add,Complex.exp_add,← inv_pow]
  linear_combination t⁻¹^2 * Complex.exp ((-1/2)*t^2) * hp

