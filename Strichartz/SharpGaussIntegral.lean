module

public import Strichartz.SharpGaussPacket
import all Strichartz.SharpGaussPacket
public import Strichartz.SharpGaussMoments
import all Strichartz.SharpGaussMoments
public import Strichartz.SharpGaussIntegrable
import all Strichartz.SharpGaussIntegrable

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Integrating the scalar majorant in the free Gaussian coordinates -/
noncomputable section
open MeasureTheory Real
namespace Strichartz.Free.Gauss
open Lens Variational

def Majorant (e r l b d q t : ℝ) : Prop :=
  ∀ z : ℂ, (1+z).re * ‖1+z‖^(4/3:ℝ) ≤
    e*‖1+z‖^(10/3:ℝ) + r + (l*z.re + b*(z^2).re - d*(z^3).re) +
      ‖z‖^2*(q + t*z.re)

variable {f g : H} {c s : ℝ}

theorem test_integral_vanish {e r l b d q t : ℝ} (h : Majorant e r l b d q t)
    (hzero : ∀ k : ℕ, 1 ≤ k → k ≤ 3 → purePower f g c k = 0) (hg : Gaussian g) (hc : 0 ≤ c) (he : c^2 = 1+s) :
    (1+s)^(2/3:ℝ)*c*pairing f g ≤
      e*((1+s)*(1+s)^(2/3:ℝ))*J f + r*constant +
        q*second f g c + t*third f g c := by
  have hL := (pairing_integrable f g).const_mul ((1+s)^(2/3:ℝ)*c)
  have h₀ := (finite f).const_mul (e*((1+s)*(1+s)^(2/3:ℝ)))
  have hg' := (finite g).const_mul r
  have h₁ := (real_power f g c (by decide : 1 ≤ 3)).const_mul l
  have h₂ := (real_power f g c (by decide : 2 ≤ 3)).const_mul b
  have h₃ := (real_power f g c (by decide : 3 ≤ 3)).const_mul (-d)
  have ha := (abs_square f g c).const_mul q
  have hb := (cubic f g c).const_mul t
  have h₄ := h₀.add hg'
  have h₅ := h₄.add h₁
  have h₆ := h₅.add h₂
  have h₇ := h₆.add h₃
  have h₈ := h₇.add ha
  have hle : ∀ᵐ p ∂volume,
      (1+s)^(2/3:ℝ)*c*(‖U f p‖^(4/3:ℝ)*(star (U f p)*U g p).re) ≤
      e*((1+s)*(1+s)^(2/3:ℝ))*density (U f p) + r*density (U g p) +
      l*(density (U g p)*((rel f g c p)^1).re) +
      b*(density (U g p)*((rel f g c p)^2).re) +
      -d*(density (U g p)*((rel f g c p)^3).re) +
      q*(density (U g p)*‖rel f g c p‖^2) +
      t*(density (U g p)*(‖rel f g c p‖^2*(rel f g c p).re)) := by
    filter_upwards [hg.nonzero_ae] with p hp
    have hz := rel_eq (f := f) c hp
    have hh := mul_le_mul_of_nonneg_left (h (rel f g c p))
      (by unfold density; positivity : 0 ≤ density (U g p))
    rw [scale_pairing hc he hz,pow_one]
    have hd := congrArg (fun x => e*x) (density_scaled hc he hz)
    linarith only [hh,hd]
  have hu := integral_mono_ae hL (h₈.add hb) hle
  rw [integral_add' h₈ hb,integral_add' h₇ ha,integral_add' h₆ h₃,integral_add' h₅ h₂,
    integral_add' h₄ h₁,integral_add' h₀ hg'] at hu
  simp only [integral_const_mul] at hu
  unfold purePower at hzero
  have heq : (∫ p, density (U g p)) = constant := hg.value_eq
  rw [hzero 1 (by decide) (by decide),hzero 2 (by decide) (by decide),
    hzero 3 (by decide) (by decide),heq] at hu
  simpa only [pairing,J,mass,density,second,third,mul_zero,add_zero] using hu

theorem test_integral {e r l b d q t : ℝ} (h : Majorant e r l b d q t)
    (m : Moments f g c s) (hg : Gaussian g) (hc : 0 ≤ c) (he : c^2 = 1+s) :
    (1+s)^(2/3:ℝ)*c*pairing f g ≤
      e*((1+s)*(1+s)^(2/3:ℝ))*J f + r*constant +
        q*second f g c + t*third f g c :=
  test_integral_vanish h m.vanishing hg hc he

end Strichartz.Free.Gauss
