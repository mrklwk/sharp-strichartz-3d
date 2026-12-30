module

public import Strichartz.RadialWitnessEvolution
import all Strichartz.RadialWitnessEvolution
public import Strichartz.TripleSeries
import all Strichartz.TripleSeries
public import Strichartz.HermiteBasis
import all Strichartz.HermiteBasis

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Actual line squeezed Gaussians, normalized by their ground-state overlap.
This removes the square-root branch from coefficient calculations. -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Stability.SixProbe.RadialLine
open Gauss.Line.Fock Gauss.Line.Fock.Basis RadialWitness

/-- The exact cross-width Gaussian integral. -/
def bridge (a b : ℂ) := ((π:ℂ)/((conj b+a)/2))^(1/2:ℂ)

theorem bridge_sq (a b : ℂ) : bridge a b ^ 2 = (π:ℂ)/((conj b+a)/2) := by
  rw [bridge,←Complex.cpow_mul_nat,show (1/2:ℂ)*(2:ℕ)=1 by norm_num,Complex.cpow_one]

theorem bridge_ne {a b : ℂ} (ha : 0<a.re) (hb : 0<b.re) : bridge a b ≠ 0 := by
  have hd : (conj b+a)/2 ≠ 0 := by
    intro he
    have hr := congrArg Complex.re he
    simp only [Complex.div_ofNat_re,Complex.add_re,Complex.conj_re,Complex.zero_re] at hr
    linarith
  intro he
  have hs := bridge_sq a b
  rw [he,zero_pow (by norm_num)] at hs
  exact (div_ne_zero (by exact_mod_cast Real.pi_ne_zero) hd) hs.symm

theorem packet_gen {a b : ℂ} (ha : 0<a.re) (hb : 0<b.re) (w : ℂ) :
    ⟪Gauss.Line.Fock.packet hb 0,gen ha w⟫_ℂ =
      bridge a b / (↑‖Gauss.Line.Fock.packet ha 0‖:ℂ) *
        Complex.exp ((-1/2+(a.re:ℂ)/(conj b+a))*w^2) := by
  have hd : ((-(conj b+a)/2):ℂ).re<0 := by
    simp only [Complex.div_ofNat_re,Complex.neg_re,Complex.add_re,Complex.conj_re]
    linarith
  have hs : (scale a:ℂ)^2=2*(a.re:ℂ) := by exact_mod_cast scale_sq ha
  have hi := integral_cexp_quadratic hd (w*(scale a:ℂ)) 0
  have he : ⟪Gauss.Line.Fock.packet hb 0,Gauss.Line.Fock.packet ha w⟫_ℂ =
      bridge a b * Complex.exp ((a.re:ℂ)/(conj b+a)*w^2) := by
    rw [L2.inner_def]
    calc
      _ = ∫ x : ℝ, Complex.exp ((-(conj b+a)/2)*(x:ℂ)^2+
          (w*(scale a:ℂ))*(x:ℂ)+0) := by
        apply integral_congr_ae
        filter_upwards [Gauss.Line.Fock.packet_ae hb 0,Gauss.Line.Fock.packet_ae ha w] with x hx hy
        rw [hx,hy,RCLike.inner_apply',Gauss.Line.Fock.kernel,Gauss.Line.Fock.kernel,
          ←Complex.exp_conj,←Complex.exp_add]
        congr 1
        simp only [map_add,map_neg,map_div₀,map_mul,map_pow,map_ofNat,map_zero,
          Complex.conj_ofReal,Complex.ofReal_mul]
        ring
      _ = _ := by
        rw [hi]
        congr 1
        · congr 2
          ring
        · congr 1
          rw [mul_pow,hs]
          field_simp
          ring
  rw [gen,inner_smul_right,he]
  calc
    _ = bridge a b / (↑‖Gauss.Line.Fock.packet ha 0‖:ℂ) *
      (Complex.exp (-w^2/2)*Complex.exp ((a.re:ℂ)/(conj b+a)*w^2)) := by ring
    _ = _ := by rw [←Complex.exp_add]; congr 2; ring

/-- The line Gaussian has the same Cayley width as the planar radial disk. -/
def disk {a z : ℂ} (ha : 0<a.re) (hz : ‖z‖<1) : LineH :=
  ((↑‖Gauss.Line.Fock.packet ha 0‖:ℂ)/conj (bridge a (diskWidth a z))) •
    Gauss.Line.Fock.packet (diskWidth_pos ha hz) 0

theorem disk_ae {a z : ℂ} (ha : 0<a.re) (hz : ‖z‖<1) :
    ∀ᵐ x : ℝ ∂volume, disk ha hz x =
      ((↑‖Gauss.Line.Fock.packet ha 0‖:ℂ)/conj (bridge a (diskWidth a z))) *
        Complex.exp (-diskWidth a z*(x:ℂ)^2/2) := by
  filter_upwards [Lp.coeFn_smul
    ((↑‖Gauss.Line.Fock.packet ha 0‖:ℂ)/conj (bridge a (diskWidth a z)))
    (Gauss.Line.Fock.packet (diskWidth_pos ha hz) 0),
    Gauss.Line.Fock.packet_ae (diskWidth_pos ha hz) 0] with x hx hy
  rw [disk,hx,Pi.smul_apply,smul_eq_mul,hy,Gauss.Line.Fock.kernel,zero_mul,add_zero]

theorem width_pair {a z : ℂ} (ha : 0<a.re) (hz : ‖z‖<1) :
    conj (diskWidth a z)+a=2*(a.re:ℂ)/(1-conj z) := by
  have hz0 : 1-z≠0 := by
    intro he
    have he' : z=1 := (sub_eq_zero.mp he).symm
    simp [he'] at hz
  have hc : 1-conj z≠0 := by
    intro he
    apply hz0
    apply (starRingEnd ℂ).injective
    simpa only [map_sub,map_one,map_zero] using he
  rw [diskWidth_fraction a hz0,map_div₀,map_add,map_mul,map_sub,map_one,
    starRingEnd_self_apply]
  have hh := Complex.add_conj a
  push_cast at hh
  field_simp
  linear_combination hh

/-- The actual Gaussian has the squeezed-vacuum coherent generating function. -/
theorem disk_gen {a z : ℂ} (ha : 0<a.re) (hz : ‖z‖<1) (w : ℂ) :
    ⟪disk ha hz,gen ha w⟫_ℂ = Complex.exp (-conj z*w^2/2) := by
  have hn : (↑‖Gauss.Line.Fock.packet ha 0‖:ℂ)≠0 := by exact_mod_cast packet_ne ha 0
  have hm := bridge_ne ha (diskWidth_pos ha hz)
  have hr : (a.re:ℂ)≠0 := by exact_mod_cast ha.ne'
  have hq : -1/2+(a.re:ℂ)/(conj (diskWidth a z)+a) = -conj z/2 := by
    rw [width_pair ha hz]
    field_simp
    ring
  rw [disk,inner_smul_left,packet_gen ha (diskWidth_pos ha hz),
    map_div₀,Complex.conj_ofReal,starRingEnd_self_apply,hq]
  field_simp

end Strichartz.Free.Stability.SixProbe.RadialLine
