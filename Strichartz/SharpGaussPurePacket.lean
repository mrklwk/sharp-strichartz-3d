module

public import Strichartz.SharpGaussPureCircle
import all Strichartz.SharpGaussPureCircle
public import Strichartz.SharpGaussPureLens
import all Strichartz.SharpGaussPureLens

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Relative free evolution of translated packets in a centered lens -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace
namespace Strichartz.Free.Gauss
open Lens

def center (a b : ℝ) (p q : R3) (θ : ℝ) :=
  cos θ • plain (drift a (back a b θ) p q)

def loc (a b : ℝ) (p q : R3) (θ : ℝ) (x : Lens.Space) :=
  (a*cos θ) • x + center a b p q θ

def packetRatio (v : R3) (x : Lens.Space) (z : ℂ) :=
  Complex.exp (-(↑‖v‖:ℂ)^2/4 * (1+z^2) - ↑⟪coord x,v⟫_ℝ * z)

private theorem diskPoint_eq (θ : ℝ) :
    diskPoint θ = ↑(cos θ) - ↑(sin θ)*Complex.I := by
  rw [diskPoint,circleMap_zero,Complex.ofReal_one,one_mul,Complex.exp_mul_I,
    ← Complex.ofReal_sin,← Complex.ofReal_cos,sin_neg,cos_neg]
  simp [sub_eq_add_neg]

private theorem disk_eq (θ : ℝ) :
    (↑(cos θ) + ↑(sin θ)*Complex.I)*diskPoint θ = 1 := by
  rw [diskPoint_eq,← sq_sub_sq,mul_pow,Complex.I_sq]
  simpa only [mul_neg_one,sub_neg_eq_add,Complex.ofReal_add,Complex.ofReal_pow,
    Complex.ofReal_one] using congrArg Complex.ofReal (cos_sq_add_sin_sq θ)

private theorem width_eq {θ : ℝ} (hθ : θ ∈ window) :
    (π:ℂ)^2 / width (time θ) = ↑(cos θ)*diskPoint θ/2 := by
  have hc := Complex.ofReal_ne_zero.mpr (cos_pos_of_mem_Ioo hθ).ne'
  rw [div_eq_iff (width_ne _),width,time,show 2*(tan θ/2) = tan θ by ring,tan_eq_sin_div_cos]
  rw [Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_ofNat]
  calc
    _ = (π:ℂ)^2 * ((↑(cos θ) + ↑(sin θ)*Complex.I)*diskPoint θ) := by rw [disk_eq,mul_one]
    _ = _ := by field_simp

private theorem packet_log {θ : ℝ} (hθ : θ ∈ window) (x v : R3) :
    -(π:ℂ)^2 * (↑‖x+v‖:ℂ)^2 / width (time θ) =
      -(π:ℂ)^2 * (↑‖x‖:ℂ)^2 / width (time θ) +
        (-(↑‖v‖:ℂ)^2/4 * (1+diskPoint θ^2) - ↑⟪cos θ • x,v⟫_ℝ * diskPoint θ) := by
  have hz : 1+diskPoint θ^2 = 2*↑(cos θ)*diskPoint θ := by
    have h := disk_eq θ
    have ht := diskPoint_eq θ
    linear_combination -h + (diskPoint θ) * ht
  have hs (y : ℝ) : -(π:ℂ)^2 * (↑y:ℂ)^2 / width (time θ) =
      -(↑(cos θ)*diskPoint θ/2) * (↑y:ℂ)^2 := by
    rw [← width_eq hθ]
    ring
  rw [hs,hs,hz,real_inner_smul_left,← Complex.ofReal_pow ‖x+v‖,norm_add_sq_real]
  push_cast
  ring

variable {a : ℝ} (ha : 0 < a) (b : ℝ) (p q : R3)

private theorem packet_at (γ : ℂ) (θ : ℝ) :
    ∀ᵐ x ∂(volume : Measure Lens.Space),
    U (wave ha b p q γ) (back a b θ,x) =
      ((phase (back a b θ) p * γ)*↑(a^(3/2:ℝ))*carrier p (coord x)) *
        (factor * amplitude (width (time θ)) *
          Complex.exp (-(π:ℂ)^2 * (↑‖a • coord x + drift a (back a b θ) p q‖:ℂ)^2 /
            width (time θ))) := by
  let t := back a b θ
  let d := drift a t p q
  have he := (wave_ae ha (time θ) p d (phase t p*γ)).trans
    (move_congr ha p d (phase t p*γ) (gaussian_flow (time θ)))
  filter_upwards [U_slice (back a b θ) (wave ha b p q γ),
    coord_volume.quasiMeasurePreserving.ae he] with x hx hu
  rw [flow_wave,back_eq ha] at hx
  exact hx.trans hu

theorem packet_factor (γ : ℂ) (r : R3) {θ : ℝ} (hθ : θ ∈ window) :
    ∀ᵐ x ∂(volume : Measure Lens.Space),
      U (wave ha b p r γ) (back a b θ,x) =
        U (wave ha b p q γ) (back a b θ,x) *
          packetRatio (r-q) (loc a b p q θ x) (diskPoint θ) := by
  filter_upwards [packet_at ha b p q γ θ,packet_at ha b p r γ θ] with x hq hr
  have hd : a • coord x + drift a (back a b θ) p r =
      a • coord x + drift a (back a b θ) p q + (r-q) := by unfold drift; abel
  have hl : coord (loc a b p q θ x) = cos θ • (a • coord x + drift a (back a b θ) p q) := by
    rw [loc,center,mul_comm a,← smul_smul,← smul_add]
    exact congrArg (fun v => cos θ • v) (coord_affine a x _)
  rw [hr,hq,hd,packet_log hθ,Complex.exp_add,packetRatio,hl]
  ring

end Strichartz.Free.Gauss
