module

public import Strichartz.LineFockNull
import all Strichartz.LineFockNull
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import all Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The Radon–Nikodym density of the overlap distribution. -/
noncomputable section
open MeasureTheory Real Filter Metric Set
open scoped InnerProductSpace ComplexConjugate Topology
namespace Strichartz.Free.Gauss.Line.Fock
open Projection Projection.Model

def distribution (A : ℂ → ℂ) := area.map (overlap A)
def raw (A : ℂ → ℂ) (t : ℝ) := ((distribution A).rnDeriv volume t).toReal
def rate (A : ℂ → ℂ) (x : ℝ) := jac x * raw A (level x)
def tail (A : ℂ → ℂ) (x : ℝ) := area.real {z | x ≤ overlap A z}

structure Admissible (A : ℂ → ℂ) : Prop where
  hol : Differentiable ℂ A
  bounded : ∀ z, overlap A z ≤ 1
  normalized : (∫ z, overlap A z ∂area) = 1/b

theorem admissible {a : ℂ} {v : LineH} (ha : 0 < a.re) (hv : ‖v‖ = 1)
    (hh : SmallLine a v) : Admissible (transform a v) :=
  ⟨entire ha v,fun z => (small ha hh z).le,unit_mass ha hv⟩

namespace Admissible
variable {A : ℂ → ℂ} (h : Admissible A)
include h

theorem continuous : Continuous (overlap A) := by
  have hc := h.hol.continuous
  unfold overlap
  fun_prop

theorem integrable : Integrable (overlap A) area := by
  by_contra hi
  have he := h.normalized
  rw [integral_undef hi] at he
  norm_num [b] at he

theorem integrable_vol : Integrable (overlap A) volume := by
  by_contra hi
  have he := h.normalized
  rw [area,integral_smul_measure,integral_undef hi,smul_zero] at he
  norm_num [b] at he

theorem compact (x : ℝ) (hx : 0 < x) : IsCompact {z | x ≤ overlap A z} :=
  compact_levels h.hol h.bounded h.integrable_vol hx

theorem nontrivial : ∃ w, A w ≠ 0 := by
  by_contra! hz
  have he := h.normalized
  norm_num [overlap,hz,b] at he

theorem ac : distribution A ≪ volume := by
  obtain ⟨w,hw⟩ := h.nontrivial
  exact distribution_ac h.hol h.compact hw

theorem noncritical : ∀ᵐ z ∂(volume : Measure ℂ), deriv A z ≠ conj z * A z := by
  obtain ⟨w,hw⟩ := h.nontrivial
  exact critical_null h.hol hw

theorem finite_upper {x : ℝ} (hx : 0 < x) : distribution A (Ici x) < ⊤ := by
  rw [distribution,Measure.map_apply h.continuous.measurable measurableSet_Ici]
  exact h.integrable.measure_ge_lt_top hx

theorem sigma : SigmaFinite (distribution A) := by
  let S := fun n : ℕ => Ici ((n:ℝ)+1)⁻¹
  apply Measure.sigmaFinite_of_countable ((countable_range S).insert (Iic 0))
  · intro t ht
    rcases ht with rfl|⟨n,rfl⟩
    · have hu : distribution A (Iic 0) ≤ distribution A ({0} : Set ℝ) := by
        rw [distribution,Measure.map_apply h.continuous.measurable measurableSet_Iic,
          Measure.map_apply h.continuous.measurable (measurableSet_singleton _)]
        exact measure_mono (fun z hz => le_antisymm hz (overlap_pos A z))
      exact hu.trans_lt ((h.ac (measure_singleton 0)).trans_lt (by simp))
    · exact h.finite_upper (by positivity)
  · apply eq_univ_of_forall
    intro x
    rcases le_or_gt x 0 with hx|hx
    · exact mem_sUnion.mpr ⟨Iic 0,mem_insert _ _,hx⟩
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt hx
    rw [one_div] at hn
    exact mem_sUnion.mpr ⟨S n,mem_insert_of_mem _ (mem_range_self n),hn.le⟩

theorem survival (x : ℝ) : (distribution A).real (Ici x) = tail A x := by
  rw [measureReal_def,distribution,Measure.map_apply h.continuous.measurable measurableSet_Ici]
  rfl

theorem raw_integral {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    IntegrableOn (raw A) (Ioc x y) ∧ (∫ t in Ioc x y, raw A t) = tail A x - tail A y := by
  haveI := h.sigma
  have hi := h.finite_upper hx
  refine ⟨Measure.integrableOn_toReal_rnDeriv (measure_ne_top_of_subset
    (show Ioc x y ⊆ Ici x from fun _ k => k.1.le) hi.ne),?_⟩
  rw [← integral_Ico_eq_integral_Ioc]
  unfold raw
  rw [Measure.setIntegral_toReal_rnDeriv h.ac,← h.survival,← h.survival]
  have he := measureReal_diff_add_inter measurableSet_Ici (μ := distribution A) (t := Ici y) hi.ne
  rw [Ici_inter_Ici,max_eq_right hxy,Ici_diff_Ici] at he
  linarith only [he]

end Admissible
end Strichartz.Free.Gauss.Line.Fock
