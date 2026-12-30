module

public import Strichartz.ProjectFactorLayer
import all Strichartz.ProjectFactorLayer

import all Mathlib.Basic.Real.Basic
import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # From the coarea bounds on a normalized overlap to its second moment -/
noncomputable section
open MeasureTheory Real Set
namespace Strichartz.Projection.Model

variable {X : Type} [MeasurableSpace X] {σ : Measure X} {f : X → ℝ}

def levels (σ : Measure X) (f : X → ℝ) (x : ℝ) := σ.real {z | level x ≤ f z}

theorem overlap_area (hp : ∀ z, 0 ≤ f z) (hb : ∀ z, f z ≤ 1)
    (ha : (∫ z, f z ∂σ) = 1/b) :
    IntegrableOn (density (levels σ f)) (Ioc 0 1) ∧
    (∫ x in Ioc 0 1, density (levels σ f) x) = 1/b := by
  have hi : Integrable f σ := by
    by_contra h
    rw [integral_undef h] at ha
    norm_num [b] at ha
  let g := fun y : ℝ => σ.real {z | y ≤ f z}
  have he : (∫ y in Ioc 0 1, g y) = 1/b :=
    (hi.integral_eq_integral_Ioc_meas_le (ae_of_all _ hp) (ae_of_all _ hb)).symm.trans ha
  have hg : IntegrableOn g (Ioc 0 1) := by
    by_contra h
    rw [integral_undef h] at he
    norm_num [b] at he
  have ht := substitute (q := fun x => x) (q' := fun _ => 1) hasDerivAt_id'
    (fun _ _ => zero_le_one) rfl rfl hg
  simp only [one_mul,he] at ht
  exact ht

theorem overlap_bound {ρ : ℝ → ℝ} (hp : ∀ z, 0 ≤ f z) (hb : ∀ z, f z ≤ 1)
    (ha : (∫ z, f z ∂σ) = 1/b) (hc : Coarea (levels σ f) ρ) :
    2*b^2*(∫ z, (f z)^2 ∂σ) < 468/1000 := by
  by_cases hn : (∫ z, (f z)^2 ∂σ) = 0
  · rw [hn]; norm_num
  have hi : Integrable (fun z => (f z)^2) σ := by
    by_contra h
    exact hn (integral_undef h)
  let g := fun y : ℝ => σ.real {z | y ≤ (f z)^2}
  have hb' (z) : (f z)^2 ≤ 1 := by simpa using pow_le_pow_left₀ (hp z) (hb z) 2
  have he : (∫ y in Ioc 0 1, g y) = (∫ z, (f z)^2 ∂σ) :=
    (hi.integral_eq_integral_Ioc_meas_le (ae_of_all _ fun z => sq_nonneg (f z))
      (ae_of_all _ hb')).symm
  have hg : IntegrableOn g (Ioc 0 1) := by
    by_contra h
    rw [integral_undef h] at he
    exact hn he.symm
  have hd (x : ℝ) : HasDerivAt (fun t : ℝ => t^2) (2*x) x := by
    simpa using (hasDerivAt_id' x).fun_pow 2
  obtain ⟨ht,ht'⟩ := substitute hd (fun _ hx => mul_nonneg (by norm_num) hx)
    (by norm_num) (by norm_num) hg
  have hm : (fun x => (1/2:ℝ)*(2*level x*jac x*g (level x^2))) =ᵐ[volume.restrict (Ioc 0 1)]
      fun x => level x*density (levels σ f) x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have h : g (level x^2) = levels σ f x := by
      unfold g levels
      congr 1
      ext z
      exact sq_le_sq₀ (level_pos hx.1).le (hp z)
    rw [h,density]
    ring
  obtain ⟨ia,ea⟩ := overlap_area hp hb ha
  have hu := hc.shape.comparison ia ((ht.const_mul (1/2:ℝ)).congr hm) ea.le
  rw [← integral_congr_ae hm,integral_const_mul,ht',he] at hu
  linarith only [hu, Projection.mass_lt]

end Strichartz.Projection.Model
