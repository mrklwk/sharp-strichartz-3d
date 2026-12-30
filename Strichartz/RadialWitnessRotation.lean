module

public import Strichartz.RadialWitnessEvolution
import all Strichartz.RadialWitnessEvolution

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Physical rotation of the entire planar Gaussian disk -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Stability.SixProbe.RadialWitness
open Gauss Gauss.Line.Fock.Basis Gauss.OscTime

/-- A normalized pure Gaussian has the exact centered density. -/
theorem pure_gaussian_centered {a C : ℂ} {p : PlaneH} (ha : 0<a.re) (hu : ‖p‖=1)
    (hp : ∀ᵐ x ∂volume, p x=C*Complex.exp (-a*(↑‖x‖:ℂ)^2/2)) :
    centered p a.re 0 := by
  have he : ∀ᵐ x ∂volume, ‖p x‖^2=‖C‖^2*exp (-a.re*‖x‖^2) := by
    filter_upwards [hp] with x hx
    rw [hx,norm_mul,mul_pow,Complex.norm_exp,← exp_natCast_mul]
    congr 2
    rw [← Complex.ofReal_pow,Complex.div_ofNat_re,Complex.mul_re,Complex.neg_re]
    simp only [Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,Nat.cast_ofNat]
    ring
  have hi : (∫ x : Plane₂, exp (-a.re*‖x‖^2)) = π/a.re := by
    simpa only [sub_zero] using gauss_int ha (0:Plane₂)
  have hn := (norm_integral p).trans (integral_congr_ae he)
  rw [hu,one_pow,integral_const_mul,hi] at hn
  have hC : ‖C‖^2=a.re/π := by
    field_simp at hn ⊢
    linarith only [hn]
  filter_upwards [he] with x hx
  simpa only [hC,sub_zero] using hx

/-- The actual free flow rotates the disk coordinate by the Gaussian time phase. -/
theorem disk_flow {a C z : ℂ} {p : PlaneH}
    (ha : 0<a.re) (hu : ‖p‖=1) (hz : ‖z‖<1)
    (hp : ∀ᵐ x ∂volume, p x=C*Complex.exp (-a*(↑‖x‖:ℂ)^2/2)) (t : ℝ) :
    planeFlow t (disk p a.re 0 z) =
      disk (planeFlow t p) (a/denom a t).re 0 (ρ a t*z) := by
  have h := pure_gaussian_centered ha hu hp
  have ht := pure_gaussian_centered (Gauss.Line.Fock.Basis.width_pos ha t)
    (by simpa only [planeFlow_norm] using hu) (gaussian_flow_ae ha hp t)
  apply Lp.ext
  filter_upwards [disk_flow_ae ha h hz hp t,
    disk_ae ht (Gauss.Line.Fock.Basis.width_pos ha t) (phase_disk_range ha hz t)] with x hf hd
  rw [hf,hd,sub_zero]
  simp only [neg_mul,neg_div]

end Strichartz.Free.Stability.SixProbe.RadialWitness
