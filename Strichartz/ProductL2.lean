module

public import Strichartz.FreeGroup
import all Strichartz.FreeGroup

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
/-! # Plane and line product vectors in the concrete L² space -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.ProductL2
variable {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SigmaFinite μ] [SigmaFinite ν]

omit [SigmaFinite μ] [SigmaFinite ν] in
theorem tensor_mem (u : Lp ℂ 2 μ) (v : Lp ℂ 2 ν) :
    MemLp (fun z => u z.1 * v z.2) 2 (μ.prod ν) := by
  have hu := (Lp.memLp u).aestronglyMeasurable
  have hv := (Lp.memLp v).aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq_norm
    ((hu.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
     (hv.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd))).mpr
  have hu' := (memLp_two_iff_integrable_sq_norm hu).mp (Lp.memLp u)
  have hv' := (memLp_two_iff_integrable_sq_norm hv).mp (Lp.memLp v)
  simpa only [Pi.mul_apply,Function.comp_apply,norm_mul,mul_pow] using hu'.mul_prod hv'

def tensor (u : Lp ℂ 2 μ) (v : Lp ℂ 2 ν) : Lp ℂ 2 (μ.prod ν) :=
  (tensor_mem u v).toLp _

omit [SigmaFinite μ] [SigmaFinite ν] in
theorem tensor_ae (u : Lp ℂ 2 μ) (v : Lp ℂ 2 ν) :
    ∀ᵐ z ∂(μ.prod ν), tensor u v z = u z.1 * v z.2 :=
  (tensor_mem u v).coeFn_toLp

theorem inner_tensor (u u' : Lp ℂ 2 μ) (v v' : Lp ℂ 2 ν) :
    ⟪tensor u v,tensor u' v'⟫_ℂ = ⟪u,u'⟫_ℂ * ⟪v,v'⟫_ℂ := by
  rw [L2.inner_def,L2.inner_def,L2.inner_def,← integral_prod_mul]
  refine integral_congr_ae ?_
  filter_upwards [tensor_ae u v,tensor_ae u' v'] with z hz hz'
  simp only [hz,hz',RCLike.inner_apply,map_mul]
  ring

theorem norm_tensor (u : Lp ℂ 2 μ) (v : Lp ℂ 2 ν) :
    ‖tensor u v‖ = ‖u‖ * ‖v‖ := by
  have h := inner_tensor u u v v
  simp only [inner_self_eq_norm_sq_to_K] at h
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow]
  exact_mod_cast h

def bar (u : Lp ℂ 2 μ) : Lp ℂ 2 μ := star u
omit [SigmaFinite μ] in
theorem bar_ae (u : Lp ℂ 2 μ) : ∀ᵐ x ∂μ, bar u x = conj (u x) := Lp.coeFn_star u

omit [SigmaFinite μ] in
theorem bar_bar (u : Lp ℂ 2 μ) : bar (bar u) = u := star_star _

omit [SigmaFinite μ] in
theorem inner_bar (u u' : Lp ℂ 2 μ) : ⟪bar u,bar u'⟫_ℂ = ⟪u',u⟫_ℂ := by
  rw [L2.inner_def,L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [bar_ae u,bar_ae u'] with z hz hz'
  simp [hz,hz',RCLike.inner_apply,mul_comm]

omit [SigmaFinite μ] in
theorem norm_bar (u : Lp ℂ 2 μ) : ‖bar u‖ = ‖u‖ := by
  have h := inner_bar u u
  simp only [inner_self_eq_norm_sq_to_K] at h
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  exact_mod_cast h
end Strichartz.ProductL2
