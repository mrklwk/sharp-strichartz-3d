module

public import Strichartz.RadialWitnessQuartic
import all Strichartz.RadialWitnessQuartic
public import Strichartz.ArcCombine
import all Strichartz.ArcCombine

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The physical fourth-moment density controls a backward-rotated
Gaussian disk pairing under the actual free evolution. -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Stability.SixProbe.RadialWitness
open Gauss Gauss.Line.Fock.Basis Gauss.OscTime

theorem backward_half_range {a : ℂ} (ha : 0<a.re) (t : ℝ) :
    ‖(1/2:ℂ)*conj (ρ a t)‖<1 := by
  rw [norm_mul,Complex.norm_conj,ρ_norm ha,mul_one]
  norm_num

theorem backward_half_overlap (u : PlaneH) {p : PlaneH} {a C : ℂ}
    (ha : 0<a.re) (hp : ‖p‖=1)
    (he : ∀ᵐ x ∂volume,p x=C*Complex.exp (-a*(↑‖x‖:ℂ)^2/2)) (t : ℝ) :
    ⟪planeFlow t u,disk (planeFlow t p) (a/denom a t).re 0 (1/2:ℂ)⟫_ℂ=
      ⟪u,disk p a.re 0 ((1/2:ℂ)*conj (ρ a t))⟫_ℂ := by
  have hf := disk_flow ha hp (backward_half_range ha t) he t
  have hh : ρ a t*((1/2:ℂ)*conj (ρ a t))=(1/2:ℂ) := by
    rw [mul_left_comm,Complex.mul_conj',ρ_norm ha]
    norm_num
  rw [hh] at hf
  rw [←hf,planeFlow_inner]

theorem mu_width {a : ℂ} (ha : 0<a.re) (t : ℝ) :
    2*(a/denom a t).re/π=μ a t := by
  rw [width_re ha,nu_sq ha,μ,←Complex.sq_norm]
  change 2*(a.re/‖denom a t‖^2)/π=2*a.re/(π*‖denom a t‖^2)
  ring

theorem free_quartic_tangent (u : PlaneH) {p : PlaneH} {a C : ℂ}
    (ha : 0<a.re) (hp : ‖p‖=1)
    (he : ∀ᵐ x ∂volume,p x=C*Complex.exp (-a*(↑‖x‖:ℂ)^2/2)) (t : ℝ)
    (hi : Integrable (fun x : Plane₂ => ‖planeFlow t u x‖^4)) :
    μ a t*(4*(⟪u,disk p a.re 0 ((1/2:ℂ)*conj (ρ a t))⟫_ℂ).re-3)≤
      4*∫x : Plane₂,‖planeFlow t u x‖^4 := by
  have ht := pure_gaussian_centered (Gauss.Line.Fock.Basis.width_pos ha t)
    (by simpa only [planeFlow_norm] using hp) (gaussian_flow_ae ha he t)
  have hh := quartic_tangent (planeFlow t u) ht (Gauss.Line.Fock.Basis.width_pos ha t) hi
  rw [mu_width ha,backward_half_overlap u ha hp he] at hh
  exact hh

end Strichartz.Free.Stability.SixProbe.RadialWitness
namespace Strichartz.Free.Decomposition
open Stability.SixProbe Stability.SixProbe.RadialWitness Gauss Gauss.OscTime
variable {F : H} {ι : Type} (d : Decomposition F ι)
local notation "o₁" => (Sum.inl () : Unit ⊕ ι)

theorem P₄_flow (t : ℝ) : d.P₄ t=4*∫x : Plane₂,‖planeFlow t (d.g o₁) x‖^4 := by
  rw [P₄,←integral_const_mul,
    ←plane_coord_preserving.integral_comp (MeasurableEquiv.toLp 2 Lens.Plane).measurableEmbedding]
  apply integral_congr_ae
  filter_upwards [planeRep_slice (d.g o₁) t] with x hx
  rw [hx]
  ring

theorem P₄_slice_integrable :
    ∀ᵐ t : ℝ ∂volume,Integrable (fun x : Plane₂ => ‖planeFlow t (d.g o₁) x‖^4) := by
  filter_upwards [(d.free_fourth o₁).1.prod_right_ae] with t ht
  apply (plane_coord_preserving.integrable_comp
    ((Lp.aestronglyMeasurable (planeFlow t (d.g o₁))).norm.pow 4)).mp
  have he := ht.const_mul (1/4:ℝ)
  apply he.congr
  filter_upwards [planeRep_slice (d.g o₁) t] with x hx
  rw [hx]
  change (1/4:ℝ)*(4*‖planeFlow t (d.g o₁) (WithLp.toLp 2 x)‖^2*
    ‖planeFlow t (d.g o₁) (WithLp.toLp 2 x)‖^2)=_
  simp only [Function.comp_apply,Pi.pow_apply]
  ring

/-- A genuine lower bound for the density appearing in `arcPlane`. -/
theorem P₄_radial_tangent {p : PlaneH} {a C : ℂ} (ha : 0<a.re) (hp : ‖p‖=1)
    (he : ∀ᵐ x ∂volume,p x=C*Complex.exp (-a*(↑‖x‖:ℂ)^2/2)) :
    ∀ᵐ t : ℝ ∂volume, μ a t*
      (4*(⟪d.g o₁,disk p a.re 0 ((1/2:ℂ)*conj (ρ a t))⟫_ℂ).re-3)≤d.P₄ t := by
  filter_upwards [d.P₄_slice_integrable] with t ht
  rw [d.P₄_flow]
  exact free_quartic_tangent (d.g o₁) ha hp he t ht

end Strichartz.Free.Decomposition
