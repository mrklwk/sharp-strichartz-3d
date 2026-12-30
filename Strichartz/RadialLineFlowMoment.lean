module

public import Strichartz.RadialLineMomentConstants
import all Strichartz.RadialLineMomentConstants
public import Strichartz.RadialLineArc
import all Strichartz.RadialLineArc
public import Strichartz.RadialWitnessFlowMoment
import all Strichartz.RadialWitnessFlowMoment

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The line spatial tangents transported through the actual free flow,
including its ground-state phase and backwards rotating disk parameter. -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Stability.SixProbe.RadialLine
open Gauss.Line.Fock Gauss.Line.Fock.Basis Gauss.OscTime RadialWitness

variable {a : ℂ} (ha : 0<a.re)

def rephased (t : ℝ) (v : LineH) : LineH := conj (groundPhase ha t) • lineFlow t v

theorem rephased_norm_ae (t : ℝ) (v : LineH) :
    ∀ᵐ x : ℝ ∂volume,‖rephased ha t v x‖=‖lineFlow t v x‖ := by
  filter_upwards [Lp.coeFn_smul (conj (groundPhase ha t)) (lineFlow t v)] with x hx
  rw [rephased,hx,Pi.smul_apply,smul_eq_mul,norm_mul,Complex.norm_conj,groundPhase_norm,one_mul]

include ha in
theorem backward_range {z : ℂ} (hz : ‖z‖<1) (t : ℝ) : ‖z*conj (ρ a t)‖<1 := by
  rw [norm_mul,Complex.norm_conj,ρ_norm ha,mul_one]
  exact hz

theorem backward_disk_overlap (v : LineH) {z : ℂ} (hz : ‖z‖<1) (t : ℝ) :
    ⟪rephased ha t v,diskAt (Gauss.Line.Fock.Basis.width_pos ha t) z⟫_ℂ=
      ⟪v,diskAt ha (z*conj (ρ a t))⟫_ℂ := by
  have hf := disk_flow ha (backward_range ha hz t) t
  have he : ρ a t*(z*conj (ρ a t))=z := by
    rw [mul_left_comm,Complex.mul_conj',ρ_norm ha]
    norm_num
  simp only [he] at hf
  rw [diskAt_eq _ hz,diskAt_eq _ (backward_range ha hz t),rephased,inner_smul_left,
    starRingEnd_self_apply,←inner_smul_right,←hf,lineFlow_inner]

theorem free_sixth_tangent (v : LineH) (t : ℝ)
    (hu : Integrable (fun x : ℝ => ‖lineFlow t v x‖^6)) :
    μ a t*(6*(⟪v,diskAt ha ((2/3:ℂ)*conj (ρ a t))⟫_ℂ).re-5)≤
      (2*√3)*∫x : ℝ,‖lineFlow t v x‖^6 := by
  have hh : (fun x : ℝ => ‖rephased ha t v x‖^6)=ᵐ[volume]
      fun x => ‖lineFlow t v x‖^6 := by
    filter_upwards [rephased_norm_ae ha t v] with x hx
    rw [hx]
  have ht := sixth_tangent (Gauss.Line.Fock.Basis.width_pos ha t) (rephased ha t v) (hu.congr hh.symm)
  rw [←diskAt_eq _ (powerRadius_range (by norm_num : (2:ℝ)<6)),
    backward_disk_overlap ha _ (powerRadius_range (by norm_num : (2:ℝ)<6)),
    integral_congr_ae hh,mu_width ha] at ht
  norm_num only [powerRadius,Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_ofNat] at ht
  exact ht

theorem free_tenth_tangent (v : LineH) (t : ℝ)
    (hu : Integrable (fun x : ℝ => ‖lineFlow t v x‖^(10/3:ℝ))) :
    μ a t*(10*(⟪v,diskAt ha ((2/5:ℂ)*conj (ρ a t))⟫_ℂ).re-9)≤
      (∫x : ℝ,‖lineFlow t v x‖^(10/3:ℝ))^3/Lens.constant := by
  have hh : (fun x : ℝ => ‖rephased ha t v x‖^(10/3:ℝ))=ᵐ[volume]
      fun x => ‖lineFlow t v x‖^(10/3:ℝ) := by
    filter_upwards [rephased_norm_ae ha t v] with x hx
    rw [hx]
  have ht := tenth_tangent (Gauss.Line.Fock.Basis.width_pos ha t) (rephased ha t v) (hu.congr hh.symm)
  rw [←diskAt_eq _ (powerRadius_range (by norm_num : (2:ℝ)<10/3)),
    backward_disk_overlap ha _ (powerRadius_range (by norm_num : (2:ℝ)<10/3)),
    integral_congr_ae hh,mu_width ha] at ht
  norm_num only [powerRadius,Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_ofNat] at ht
  exact ht

theorem sixth_implies_fractional (u : LineH) (hu : Integrable (fun x : ℝ => ‖u x‖^6)) :
    Integrable (fun x : ℝ => ‖u x‖^(10/3:ℝ)) := by
  have h2 := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)
  apply (h2.add hu).mono' ((Lp.aestronglyMeasurable u).norm.aemeasurable.pow_const _).aestronglyMeasurable
  refine .of_forall fun x => ?_
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  change ‖u x‖^(10/3:ℝ)≤‖u x‖^2+‖u x‖^6
  rcases le_total ‖u x‖ 1 with hx | hx
  · have hh := Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg (u x)) hx
      (by norm_num : (0:ℝ)≤2) (by norm_num : (2:ℝ)≤10/3)
    norm_num at hh
    nlinarith only [hh,pow_nonneg (norm_nonneg (u x)) 6]
  · have hh := Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (10/3:ℝ)≤6)
    norm_num at hh
    nlinarith only [hh,sq_nonneg ‖u x‖]

end Strichartz.Free.Stability.SixProbe.RadialLine
namespace Strichartz.Free.Decomposition
open Stability.SixProbe.RadialLine Gauss.OscTime
variable {F : H} {ι : Type} (d : Decomposition F ι)
local notation "o₁" => (Sum.inl () : Unit ⊕ ι)

theorem P₆_flow (t : ℝ) : d.P₆ t=(2*√3)*∫x : ℝ,‖lineFlow t (d.v o₁) x‖^6 := by
  rw [P₆,Center.third,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [lineRep_slice (d.v o₁) t] with x hx
  rw [hx]
  ring

theorem P₆_slice_integrable :
    ∀ᵐ t : ℝ ∂volume,Integrable (fun x : ℝ => ‖lineFlow t (d.v o₁) x‖^6) := by
  filter_upwards [(d.free_sixth o₁).1.prod_right_ae] with t ht
  have hi := ht.const_mul (2*√(3:ℝ))⁻¹
  apply hi.congr
  filter_upwards [lineRep_slice (d.v o₁) t] with x hx
  rw [hx]
  have hh : (2*√(3:ℝ))≠0 := by positivity
  field_simp

theorem lineCube_slice_flow (t : ℝ) : Extract.slice d.lineCube t/Lens.constant=
    (∫x : ℝ,‖lineFlow t (d.v o₁) x‖^(10/3:ℝ))^3/Lens.constant := by
  rw [lineCube,Extract.slice_cube,Strichartz.mass]
  congr 2
  apply integral_congr_ae
  filter_upwards [lineRep_slice (d.v o₁) t] with x hx
  rw [hx]

theorem P₆_radial_tangent {a : ℂ} (ha : 0<a.re) :
    ∀ᵐ t : ℝ ∂volume,μ a t*
      (6*(⟪d.v o₁,diskAt ha ((2/3:ℂ)*conj (ρ a t))⟫_ℂ).re-5)≤d.P₆ t := by
  filter_upwards [d.P₆_slice_integrable] with t ht
  rw [d.P₆_flow]
  exact free_sixth_tangent ha (d.v o₁) t ht

theorem lineCube_radial_tangent {a : ℂ} (ha : 0<a.re) :
    ∀ᵐ t : ℝ ∂volume,μ a t*
      (10*(⟪d.v o₁,diskAt ha ((2/5:ℂ)*conj (ρ a t))⟫_ℂ).re-9)≤
        Extract.slice d.lineCube t/Lens.constant := by
  filter_upwards [d.P₆_slice_integrable] with t ht
  rw [d.lineCube_slice_flow]
  exact free_tenth_tangent ha (d.v o₁) t (sixth_implies_fractional _ ht)

end Strichartz.Free.Decomposition
