module

public import Strichartz.OscTimeMass
import all Strichartz.OscTimeMass

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The phase winds once around the unit circle. For a nonconstant
positive power, integrating its exact derivative gives zero because the
rational phase has the same limit at both ends of the line. -/
noncomputable section
open MeasureTheory Real Filter
open scoped ComplexConjugate Topology
namespace Strichartz.Free.Gauss.OscTime

private def slope (a : ℂ) := 2 * Complex.I * a

private theorem d_affine (a : ℂ) (t : ℝ) : d a t = 1 + slope a * (t:ℂ) := by
  unfold d slope
  ring

private theorem affine_deriv (z : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => 1 + z * (s:ℂ)) z t := by
  simpa using (((hasDerivAt_id' t).ofReal_comp.const_mul z).const_add 1)

variable {a : ℂ} (ha : 0 < a.re)
include ha

private theorem ρ_limit {L : Filter ℝ}
    (hi : Tendsto (fun t : ℝ => t⁻¹) L (𝓝 0)) (hn : ∀ᶠ t in L, t ≠ 0) :
    Tendsto (ρ a) L (𝓝 (conj (slope a) / slope a)) := by
  have hs : slope a ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) (a_ne ha)
  have ht (z : ℂ) : Tendsto (fun t : ℝ => (t:ℂ)⁻¹ + z) L (𝓝 z) := by
    simpa using hi.ofReal.add_const z
  apply ((ht (conj (slope a))).div (ht (slope a)) hs).congr'
  filter_upwards [hn] with t ht
  have hne : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  simp only [Pi.div_apply,ρ,d_affine,map_add,map_one,map_mul,Complex.conj_ofReal]
  have he (z : ℂ) : (t:ℂ)⁻¹ + z = (1 + z * t) / (t:ℂ) := by
    field_simp
  rw [he,he,div_div_div_cancel_right₀ hne]

theorem ρ_deriv (t : ℝ) :
    HasDerivAt (ρ a) ((-2 * (π:ℂ) * Complex.I) * μ a t * ρ a t) t := by
  have hd : HasDerivAt (d a) (slope a) t := by
    simp_rw [show d a = fun s : ℝ => 1 + slope a * (s:ℂ) from funext (d_affine a)]
    exact affine_deriv _ _
  have hc : HasDerivAt (fun s => conj (d a s)) (conj (slope a)) t := by
    simp only [d_affine,map_add,map_one,map_mul,Complex.conj_ofReal]
    exact affine_deriv _ _
  have hs : conj (slope a) * d a t - conj (d a t) * slope a =
      -4 * Complex.I * (a.re:ℂ) := by
    have hh := Complex.add_conj a
    push_cast at hh
    simp only [d_affine,slope,map_mul,map_add,map_ofNat,map_one,Complex.conj_I,
      Complex.conj_ofReal]
    linear_combination -2 * Complex.I * hh
  have hn := d_ne ha t
  have hcn : conj (d a t) ≠ 0 := by simpa using hn
  have hp : (π:ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  have he : (-2 * (π:ℂ) * Complex.I) * μ a t * ρ a t =
      (conj (slope a) * d a t - conj (d a t) * slope a) / d a t^2 := by
    rw [hs,μ,ρ,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_pow,
      ← Complex.mul_conj',Complex.ofReal_ofNat]
    field_simp
    ring
  rw [he]
  exact hc.div hd hn

theorem power_integrable (n : ℕ) :
    Integrable (fun t => (μ a t:ℂ) * ρ a t^n) := by
  have hc := ρ_cont ha
  have hm := μ_cont ha
  refine (μ_integrable ha).mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards with t
  simp [norm_pow,ρ_norm ha,Real.norm_of_nonneg (μ_pos ha t).le]

theorem power_mean (n : ℕ) :
    (∫ t, (μ a t:ℂ) * ρ a t^n) = (0:ℂ)^n := by
  cases n with
  | zero =>
    simp only [pow_zero,mul_one]
    erw [integral_ofReal (𝕜 := ℂ),μ_mass ha]
    rfl
  | succ n =>
    let c := ((n+1:ℕ):ℂ) * (-2 * (π:ℂ) * Complex.I)
    have hne : c ≠ 0 := by
      have hp : (π:ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
      exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
        (mul_ne_zero (mul_ne_zero (by norm_num) hp) Complex.I_ne_zero)
    have hd (t : ℝ) : HasDerivAt (fun s => ρ a s^(n+1))
        (c * ((μ a t:ℂ) * ρ a t^(n+1))) t := by
      have h := (ρ_deriv ha t).pow (n+1)
      simp only [Nat.add_sub_cancel,Pi.pow_def] at h
      convert h using 1
      unfold c
      rw [pow_succ]
      ring
    have hbot := (ρ_limit ha tendsto_inv_atBot_zero (eventually_ne_atBot 0)).pow (n+1)
    have htop := (ρ_limit ha tendsto_inv_atTop_zero (eventually_ne_atTop 0)).pow (n+1)
    have hi := integral_of_hasDerivAt_of_tendsto hd
      ((power_integrable ha (n+1)).const_mul c) hbot htop
    erw [integral_const_mul c (fun t => (μ a t:ℂ) * ρ a t^(n+1)),sub_self] at hi
    rw [zero_pow (Nat.succ_ne_zero _)]
    exact (mul_eq_zero.mp hi).resolve_left hne

private theorem moment_le (j k : ℕ) (hle : k ≤ j) :
    (∫ t, (μ a t:ℂ) * (ρ a t ^ j * conj (ρ a t) ^ k)) =
      if j=k then (1:ℂ) else 0 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hle
  have he (t : ℝ) : ρ a t ^ (k+n) * conj (ρ a t) ^ k = ρ a t ^ n := by
    have hc : ρ a t * conj (ρ a t) = 1 := by rw [Complex.mul_conj',ρ_norm ha]; norm_num
    rw [pow_add,mul_right_comm,← mul_pow,hc,one_pow,one_mul]
  simp_rw [he]
  rw [power_mean ha]
  by_cases hn : n=0 <;> simp [hn]

theorem moment (j k : ℕ) :
    (∫ t, (μ a t:ℂ) * (ρ a t ^ j * conj (ρ a t) ^ k)) =
      if j=k then (1:ℂ) else 0 := by
  rcases le_total k j with h|h
  · exact moment_le ha j k h
  have he := congrArg (conj : ℂ → ℂ) (moment_le ha k j h)
  erw [← integral_conj (𝕜 := ℂ)
    (f := fun t => (μ a t:ℂ) * (ρ a t ^ k * conj (ρ a t) ^ j))] at he
  simpa only [map_mul,map_pow,starRingEnd_self_apply,apply_ite,Complex.conj_ofReal,
    map_zero,map_one,mul_comm,eq_comm] using he

end Strichartz.Free.Gauss.OscTime
