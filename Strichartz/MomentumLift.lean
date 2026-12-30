module

public import Strichartz.MomentumSpan
import all Strichartz.MomentumSpan

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # The measure on the set of conserved momenta and energies -/
noncomputable section
open MeasureTheory Submodule
open scoped InnerProductSpace
namespace Strichartz.Free.Collision
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X}
    {ν : Measure Y} {Ω : Set Y} {c : ℝ} {J : X → Y} {S : Set (Lp ℂ 2 μ)}

def shell (ν : Measure Y) (Ω : Set Y) (c : ℝ) := ENNReal.ofReal c • ν.restrict Ω

theorem lift_mem (hc : 0 < c) (hs : MeasurableSet Ω) (g : Lp ℂ 2 (shell ν Ω c)) :
    MemLp (Ω.indicator (⇑g)) 2 ν := by
  rw [memLp_indicator_iff_restrict hs.nullMeasurableSet]
  have hn := (ENNReal.ofReal_pos.mpr hc).ne'
  refine (Lp.memLp g).of_measure_le_smul (ENNReal.inv_ne_top.mpr hn) ?_
  rw [shell,smul_smul,ENNReal.inv_mul_cancel hn ENNReal.ofReal_ne_top,one_smul]

def density (hc : 0 < c) (hs : MeasurableSet Ω) (g : Lp ℂ 2 (shell ν Ω c)) : Lp ℂ 2 ν :=
  (lift_mem hc hs g).toLp _

theorem density_ae (hc : 0 < c) (hs : MeasurableSet Ω) (g : Lp ℂ 2 (shell ν Ω c)) :
    ⇑(density hc hs g) =ᵐ[ν] Ω.indicator (⇑g) := (lift_mem hc hs g).coeFn_toLp

theorem shell_int (hc : 0 < c) (hs : MeasurableSet Ω)
    (h : MeasurePreserving J μ (shell ν Ω c)) {G : Y → ℂ} (hG : Measurable G) :
    (∫ x, G (J x) ∂μ) = c • ∫ y, Ω.indicator G y ∂ν := by
  rw [← integral_map h.measurable.aemeasurable hG.aestronglyMeasurable, h.map_eq,
    shell,integral_smul_measure,ENNReal.toReal_ofReal hc.le,integral_indicator hs]

theorem lift_inner (hc : 0 < c) (hs : MeasurableSet Ω)
    (h : MeasurePreserving J μ (shell ν Ω c)) {p q : Lp ℂ 2 μ}
    {g k : Lp ℂ 2 (shell ν Ω c)}
    (hp : ∀ᵐ x ∂μ, p x = g (J x)) (hq : ∀ᵐ x ∂μ, q x = k (J x)) :
    ⟪p,q⟫_ℂ = c • ⟪density hc hs g,density hc hs k⟫_ℂ := by
  rw [L2.inner_def,L2.inner_def]
  have hm : Measurable (fun y => ⟪g y,k y⟫_ℂ) :=
    (continuous_inner.measurable.comp ((Lp.stronglyMeasurable g).measurable.prodMk
      (Lp.stronglyMeasurable k).measurable))
  refine Eq.trans ?_ ((shell_int hc hs h hm).trans ?_)
  · apply integral_congr_ae
    filter_upwards [hp,hq] with x hx hy
    rw [hx,hy]
  · congr 1
    apply integral_congr_ae
    filter_upwards [density_ae hc hs g,density_ae hc hs k] with y hy hz
    rw [hy,hz]
    by_cases hy' : y ∈ Ω <;> simp [hy']

theorem lift_test (hc : 0 < c) (hs : MeasurableSet Ω)
    (h : MeasurePreserving J μ (shell ν Ω c)) (hf : Family μ J S)
    {f : Lp ℂ 2 μ} {g : Lp ℂ 2 (shell ν Ω c)}
    (hg : ∀ᵐ x ∂μ, proj S f x = g (J x)) {φ : Y → ℂ}
    (hm : Measurable φ) (hi : MemLp φ 2 ν) :
    (∫ x, φ (J x) * f x ∂μ) = ∫ y, φ y * ((c : ℂ) • density hc hs g : Lp ℂ 2 ν) y ∂ν := by
  have hi' : MemLp φ 2 (shell ν Ω c) := (hi.restrict Ω).smul_measure ENNReal.ofReal_ne_top
  rw [hf.test f hm (hi'.comp_measurePreserving h)]
  have hm' : Measurable (fun y => φ y * g y) := hm.mul (Lp.stronglyMeasurable g).measurable
  refine Eq.trans ?_ ((shell_int hc hs h hm').trans ?_)
  · apply integral_congr_ae
    filter_upwards [hg] with x hx
    rw [hx]
  · refine Eq.trans (integral_smul (μ := ν) c (Ω.indicator (fun y => φ y * g y))).symm ?_
    apply integral_congr_ae
    filter_upwards [density_ae hc hs g, Lp.coeFn_smul (c:ℂ) (density hc hs g)] with y hy hz
    rw [hz,Pi.smul_apply,hy]
    by_cases hy' : y ∈ Ω
    · simp only [Set.indicator_of_mem hy',smul_eq_mul]
      change (c:ℂ) * (φ y * g y) = φ y * ((c:ℂ) * g y)
      ring
    · simp [hy']

end Strichartz.Free.Collision
