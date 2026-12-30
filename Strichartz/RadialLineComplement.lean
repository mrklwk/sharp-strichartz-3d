module

public import Strichartz.RadialLineArcMean
import all Strichartz.RadialLineArcMean

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Exact complementary-arc means for the physical line Gaussian disk. -/
noncomputable section
open MeasureTheory Real Set Metric
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Stability.SixProbe.RadialWitness

theorem physicalArc_measurable {r φ : ℝ} (hr : 0<r) (hφ1 : φ<π) :
    MeasurableSet (physicalArc r φ) := by
  have he : physicalArc r φ=(fun t : ℝ => Real.arctan (2*r*t)) ⁻¹' Ioc (-φ/2) (φ/2) := by
    ext t
    constructor
    · rintro ⟨θ,hθ,rfl⟩
      change -φ/2<Real.arctan (2*r*localTime r θ) ∧ Real.arctan (2*r*localTime r θ)≤φ/2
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
  rw [he]
  exact measurableSet_Ioc.preimage (Real.continuous_arctan.comp (by fun_prop)).measurable

end Strichartz.Free.Stability.SixProbe.RadialWitness
namespace Strichartz.Free.Stability.SixProbe.RadialLine
open Gauss.Line.Fock Gauss.OscTime RadialWitness

theorem physicalArc_backward_disk (g : LineH) {r φ : ℝ} (R : ℝ)
    (hr : 0<r) (hφ : 0≤φ) (hφ1 : φ<π) :
    (∫t in physicalArc r φ,(μ (r:ℂ) t:ℂ)*
      ⟪g,diskAt (a:=(r:ℂ)) hr ((R:ℂ)*conj (ρ (r:ℂ) t))⟫_ℂ)=arcDisk (a:=(r:ℂ)) g hr R φ := by
  have hsub : Ioc (-φ/2) (φ/2)⊆Lens.window := by
    intro θ hθ
    constructor <;> linarith [hθ.1,hθ.2]
  rw [physicalArc,physical_time_arc_integral hr measurableSet_Ioc hsub
    (fun w : ℂ => ⟪g,diskAt (a:=(r:ℂ)) hr ((R:ℂ)*conj w)⟫_ℂ)]
  let f : ℝ → ℂ := fun θ => ⟪g,diskAt (a:=(r:ℂ)) hr ((R:ℂ)*Complex.exp (-Complex.I*(θ:ℂ)))⟫_ℂ
  have he (θ : ℝ) : ⟪g,diskAt (a:=(r:ℂ)) hr ((R:ℂ)*conj (Complex.exp (-2*Complex.I*(θ:ℂ))))⟫_ℂ=
      f (-2*θ) := by
    dsimp only [f]
    rw [←Complex.exp_conj]
    have hx : conj (-2*Complex.I*(θ:ℂ))=-Complex.I*((-2*θ:ℝ):ℂ) := by
      simp only [map_mul,map_neg,map_ofNat,Complex.conj_I,Complex.conj_ofReal]
      push_cast
      ring
    rw [hx]
  simp_rw [he]
  rw [←intervalIntegral.integral_of_le (show -φ/2≤φ/2 by linarith),
    intervalIntegral.integral_comp_mul_left f (by norm_num : (-2:ℝ)≠0)]
  rw [show (-2:ℝ)*(-φ/2)=φ by ring,show (-2:ℝ)*(φ/2)=-φ by ring,
    intervalIntegral.integral_symm,arcDisk]
  erw [Complex.real_smul]
  change (1/π:ℂ)*((↑((-2:ℝ)⁻¹):ℂ)*(-(∫θ in -φ..φ,f θ)))=
    (∫θ in -φ..φ,f θ)/(2*π:ℂ)
  push_cast
  ring

theorem physicalArc_complement_disk (g : LineH) {r R φ : ℝ}
    (hr : 0<r) (hR : 0≤R) (hR1 : R<1) (hφ : 0≤φ) (hφ1 : φ<π) :
    (∫t in (physicalArc r φ)ᶜ,(μ (r:ℂ) t:ℂ)*
      ⟪g,diskAt (a:=(r:ℂ)) hr ((R:ℂ)*conj (ρ (r:ℂ) t))⟫_ℂ)=
      ⟪g,unitPacket (a:=(r:ℂ)) hr 0⟫_ℂ-arcDisk (a:=(r:ℂ)) g hr R φ := by
  have hi := weighted_pairing_integrable (a:=(r:ℂ)) hr g hR hR1 (show Continuous (fun t => conj (ρ (r:ℂ) t)) from (ρ_cont hr).star)
    (fun t => by rw [Complex.norm_conj,ρ_norm hr])
  rw [setIntegral_compl (physicalArc_measurable hr hφ1) hi,
    backward_pairing_mean (a:=(r:ℂ)) hr g hR hR1,physicalArc_backward_disk g R hr hφ hφ1]

theorem physicalArc_complement_mass {r φ : ℝ}
    (hr : 0<r) (hφ : 0≤φ) (hφ1 : φ<π) :
    (∫t in (physicalArc r φ)ᶜ,μ (r:ℂ) t)=1-φ/π := by
  rw [setIntegral_compl (physicalArc_measurable hr hφ1) (μ_integrable (a:=(r:ℂ)) hr),
    μ_mass hr,physicalArc_mass hr hφ hφ1]

end Strichartz.Free.Stability.SixProbe.RadialLine
