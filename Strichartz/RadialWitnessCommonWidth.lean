module

public import Strichartz.RadialLineRadial
import all Strichartz.RadialLineRadial
public import Strichartz.RadialWitnessPlaneRadial
import all Strichartz.RadialWitnessPlaneRadial

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Synchronizing the physical time arcs and common Gaussian tests for
distinct positive real base widths. No equality of those base widths
is required. Center and chirp normalization remain separate. -/
noncomputable section
open MeasureTheory Real Set
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Stability.SixProbe.RadialWitness
open Gauss

def targetParameter (r b : ℝ) : ℝ := (b-r)/(b+r)

theorem targetParameter_range {r b : ℝ} (hr : 0<r) (hb : 0<b) :
    |targetParameter r b|<1 := by
  unfold targetParameter
  rw [abs_lt]
  constructor
  · apply (lt_div_iff₀ (add_pos hb hr)).mpr
    linarith
  · apply (div_lt_one (add_pos hb hr)).mpr
    linarith

theorem targetParameter_width {r b : ℝ} (hr : 0<r) (hb : 0<b) :
    diskWidth (r:ℂ) (targetParameter r b:ℂ)=(b:ℂ) := by
  have hbr : (b:ℂ)+(r:ℂ)≠0 := by exact_mod_cast (add_pos hb hr).ne'
  have hr' : (r:ℂ)≠0 := by exact_mod_cast hr.ne'
  unfold diskWidth targetParameter
  simp only [Complex.ofReal_re,Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_add]
  field_simp [hbr,hr']
  <;> ring

/-- The two prescribed test Gaussians have exactly one physical width. -/
theorem distinct_base_common_test {p : PlaneH} {r s b : ℝ} {y : Plane₂}
    (hp : Width (r:ℂ) p) (hc : centered p r y) (hs : 0<s) (hb : 0<b) :
    Width (b:ℂ) (normalized p r y (targetParameter r b:ℂ)) ∧
    Width (b:ℂ) (RadialLine.normalized (a:=(s:ℂ)) hs
      (by simpa using targetParameter_range hs hb : ‖(targetParameter s b:ℂ)‖<1)) ∧
    Gaussian (separatedInput (normalized p r y (targetParameter r b:ℂ))
      (RadialLine.normalized (a:=(s:ℂ)) hs
        (by simpa using targetParameter_range hs hb : ‖(targetParameter s b:ℂ)‖<1))) := by
  have hr : 0<r := hp.2.1
  have hP := normalized_width hp hc
    (by simpa using targetParameter_range hr hb : ‖(targetParameter r b:ℂ)‖<1)
  have hL := RadialLine.normalized_width (a:=(s:ℂ)) hs
    (by simpa using targetParameter_range hs hb : ‖(targetParameter s b:ℂ)‖<1)
  change Width (diskWidth (r:ℂ) (targetParameter r b:ℂ)) (normalized p r y (targetParameter r b:ℂ)) at hP
  rw [targetParameter_width hr hb] at hP
  rw [targetParameter_width hs hb] at hL
  exact ⟨hP,hL,hP.product hL⟩

def cutoffAngle (r T : ℝ) : ℝ := 2*Real.arctan (2*r*T)

theorem cutoffAngle_nonneg {r T : ℝ} (hr : 0<r) (hT : 0≤T) : 0≤cutoffAngle r T := by
  unfold cutoffAngle
  apply mul_nonneg (by norm_num)
  exact Real.arctan_nonneg.mpr (by positivity)

theorem cutoffAngle_lt_pi (r T : ℝ) : cutoffAngle r T<π := by
  unfold cutoffAngle
  linarith [Real.arctan_lt_pi_div_two (2*r*T)]

theorem physicalArc_mem_iff {r φ t : ℝ} (hr : 0<r) (hφ1 : φ<π) :
    t∈physicalArc r φ ↔ -φ/2<Real.arctan (2*r*t) ∧ Real.arctan (2*r*t)≤φ/2 := by
  constructor
  · rintro ⟨θ,hθ,rfl⟩
    have he : 2*r*localTime r θ=Real.tan θ := by
      unfold localTime Lens.time
      field_simp
    rw [he,Real.arctan_tan (by linarith [hθ.1]) (by linarith [hθ.2])]
    exact hθ
  · intro ht
    refine ⟨Real.arctan (2*r*t),ht,?_⟩
    unfold localTime Lens.time
    rw [Real.tan_arctan]
    field_simp

/-- One cutoff selects the same physical arc in every real-width frame. -/
theorem physicalArc_cutoff {r : ℝ} (hr : 0<r) (T : ℝ) :
    physicalArc r (cutoffAngle r T)=Ioc (-T) T := by
  ext t
  rw [physicalArc_mem_iff hr (cutoffAngle_lt_pi r T)]
  have hl : -cutoffAngle r T/2=Real.arctan (2*r*(-T)) := by
    simp only [cutoffAngle,mul_neg,Real.arctan_neg]
    ring
  have hu : cutoffAngle r T/2=Real.arctan (2*r*T) := by unfold cutoffAngle; ring
  rw [hl,hu,Real.arctan_lt_arctan_iff,Real.arctan_le_arctan_iff]
  have h2r : 0<2*r := by positivity
  constructor
  · rintro ⟨ht,hu⟩
    constructor <;> nlinarith
  · rintro ⟨ht,hu⟩
    constructor <;> nlinarith

theorem physicalArc_common_cutoff {r s : ℝ} (hr : 0<r) (hs : 0<s) (T : ℝ) :
    physicalArc r (cutoffAngle r T)=physicalArc s (cutoffAngle s T) := by
  rw [physicalArc_cutoff hr,physicalArc_cutoff hs]

end Strichartz.Free.Stability.SixProbe.RadialWitness
