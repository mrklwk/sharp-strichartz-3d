module

public import Strichartz.WeightedLowFinite
import all Strichartz.WeightedLowFinite

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The literal normalized spatial second moment for finite Hermite
waves, with the exact constant 3/10 and no remaining spectral premise. -/
noncomputable section
open MeasureTheory Finset
open scoped ComplexConjugate InnerProductSpace
namespace Strichartz.Free.Gauss.Signed.Coordinates.WeightedLow
open Line.Fock.Basis

theorem gaussian_plane_integral (f : PlaneH) :
    (⟪f,gaussianAct f⟫_ℂ).re=(5/3:ℝ)*∫ x,gaussianWeight.val x*‖f x‖^2 := by
  have he : (⟪f,gaussianWeight.act volume f⟫_ℂ).re=∫ x,gaussianWeight.val x*‖f x‖^2 := by
    rw [L2.inner_def]
    calc
      _ = ∫ x : Plane₂,(⟪f x,gaussianWeight.act volume f x⟫_ℂ).re :=
        (Complex.reCLM.integral_comp_comm
          (L2.integrable_inner (𝕜:=ℂ) f (gaussianWeight.act volume f))).symm
      _ = _ := ?_
    apply integral_congr_ae
    filter_upwards [gaussianWeight.act_ae f] with x hx
    rw [RCLike.inner_apply',hx]
    have hc : conj (f x)*((gaussianWeight.val x:ℂ)*f x)=
        (gaussianWeight.val x:ℂ)*(conj (f x)*f x) := by ring
    rw [hc,Complex.conj_mul']
    simp only [← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.ofReal_re]
  rw [gaussianAct,_root_.smul_apply,inner_smul_right]
  norm_num [Complex.mul_re,he]

variable {p : PlaneH} {hp : Width (1:ℂ) p} (w : Coordinates hp)

theorem planar_finite_wave_degrees (D : Finset Sector) (S : Sector → Finset ℕ)
    (c : Sector → ℕ → ℂ) {a : ℂ} (ha : 0<a.re) (t : ℝ) :
    planarFiniteWave w D S c a t=
      ∑ d ∈ D,∑ n ∈ S d,(modePhase a t^(2*n+d.1)*c d n) • w.modes (n,d.1,d.2) := by
  unfold planarFiniteWave angularWave angularFinite
  apply sum_congr rfl
  intro d hd
  rw [smul_sum]
  apply sum_congr rfl
  intro n hn
  rw [smul_smul,pow_add,pow_mul,modePhase_sq ha]
  congr 1
  ring

theorem finite_second_integral (hc₀ : w.c=0) (hd₀ : w.d=0)
    (D : Finset Sector) (S : Sector → Finset ℕ) (c : Sector → ℕ → ℂ)
    (hD : ∀ d ∈ D,¬(d.1=0 ∧ d.2=1))
    (hc : ∀ d ∈ D,∀ n,2*n+d.1≤2 → c d n=0)
    {a : ℂ} (ha : 0<a.re) :
    (∫ t : ℝ,OscTime.μ a t*((5/3:ℝ)*∫ x : Plane₂,gaussianWeight.val x*
      ‖planarFiniteWave w D S c a t x‖^2)^2)≤(3/10:ℝ)*‖planarInput w D S c‖^4 := by
  simpa only [gaussian_plane_integral] using
    (finite_second_moment w hc₀ hd₀ D S c hD hc ha).2

theorem finite_unit_second_integral (hc₀ : w.c=0) (hd₀ : w.d=0)
    (D : Finset Sector) (S : Sector → Finset ℕ) (c : Sector → ℕ → ℂ)
    (hD : ∀ d ∈ D,¬(d.1=0 ∧ d.2=1))
    (hc : ∀ d ∈ D,∀ n,2*n+d.1≤2 → c d n=0)
    (hn : ‖planarInput w D S c‖=1) {a : ℂ} (ha : 0<a.re) :
    (∫ t : ℝ,OscTime.μ a t*((5/3:ℝ)*∫ x : Plane₂,gaussianWeight.val x*
      ‖planarFiniteWave w D S c a t x‖^2)^2)≤3/10 := by
  simpa only [hn,one_pow,mul_one] using finite_second_integral w hc₀ hd₀ D S c hD hc ha

end Strichartz.Free.Gauss.Signed.Coordinates.WeightedLow
