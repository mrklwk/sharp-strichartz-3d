module

public import Strichartz.SmoothEuler
import all Strichartz.SmoothEuler
public import Mathlib.Algebra.QuadraticDiscriminant
import all Mathlib.Algebra.QuadraticDiscriminant

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # A uniform Euler estimate without smoothing the test direction

For each unit input, the squared error in the Euler equation is bounded by
twice the best constant times the deficit, uniformly over unit test directions.
The bound follows from the supporting inequality and a scalar discriminant.
-/
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace Topology
namespace Strichartz.Free.Variational
open Lens SmoothMax

def pairing (f g : H) : ℝ :=
  ∫ z, ‖U f z‖^(4/3:ℝ) * (star (U f z) * U g z).re

private theorem flow_sum (f g : H) (r : ℝ) :
    U (f + r • g) =ᵐ[volume] fun z => U f z + r • U g z := by
  have hl := linear_U 1 r f g
  rw [one_smul] at hl
  filter_upwards [hl] with z hz
  exact hz.trans (congrArg (· + r • U g z) (one_smul ℝ (U f z)))

theorem pairing_integrable (f g : H) :
    Integrable (fun z => ‖U f z‖^(4/3:ℝ) * (star (U f z) * U g z).re) := by
  apply euler_integrable
  intro r
  apply (finite (f + r • g)).congr
  filter_upwards [flow_sum f g r] with z hz
  exact congrArg density hz

private theorem point_self (a : ℂ) :
    ‖a‖^(4/3:ℝ) * (star a * a).re = density a := by
  rw [Complex.star_def,Complex.conj_mul',← Complex.ofReal_pow,Complex.ofReal_re,
    ← Real.rpow_add_natCast' (norm_nonneg a) (by norm_num : (4/3:ℝ) + ↑(2:ℕ) ≠ 0),
    show (4/3:ℝ) + ↑(2:ℕ) = 10/3 by norm_num]
  rfl

private theorem point_bound (a b : ℂ) :
    ‖a‖^(4/3:ℝ) * (star a * b).re ≤ 7/10*density a + 3/10*density b := by
  have h := euler_support a (b-a) 1
  erw [one_smul ℝ (b-a)] at h
  rw [show a+(b-a) = b by ring,mul_sub (star a) b a,Complex.sub_re,
    mul_sub (‖a‖^(4/3:ℝ)),point_self a] at h
  unfold density at h ⊢
  linarith only [h]

theorem pairing_bound (f g : H) :
    pairing f g ≤ 7/10*J f + 3/10*J g := by
  have hi := (finite f).const_mul (7/10)
  have hj := (finite g).const_mul (3/10)
  have he := integral_mono (pairing_integrable f g) (hi.add hj)
    (fun z => point_bound (U f z) (U g z))
  rw [integral_add' hi hj,integral_const_mul,integral_const_mul] at he
  exact he

private theorem pairing_scale (f g : H) (r : ℝ) :
    pairing f ((r:ℂ) • g) = r * pairing f g := by
  unfold pairing
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [U_mul (r:ℂ) g] with z hz
  rw [hz,mul_left_comm (star _) (r:ℂ)]
  simp only [Complex.mul_re (↑r) _,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  ring

private theorem pairing_sum (f g : H) (r : ℝ) :
    pairing f (f + r • g) = J f + r * pairing f g := by
  unfold pairing J mass
  erw [← integral_const_mul,← integral_add (finite f) ((pairing_integrable f g).const_mul r)]
  apply integral_congr_ae
  filter_upwards [flow_sum f g r] with z hz
  rw [hz,mul_add (star (U f z)),mul_smul_comm,Complex.add_re,Complex.smul_re,
    smul_eq_mul,mul_add (‖U f z‖^(4/3:ℝ)),point_self]
  ring

theorem pairing_le_norm {f : H} (hf : ‖f‖ = 1) (g : H) :
    pairing f g ≤ value J * ‖g‖ := by
  obtain ⟨u,hu,he⟩ := law.normalize g
  have hp := pairing_scale f u ‖g‖
  rw [he] at hp
  rw [hp,mul_comm (value J)]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  linarith only [pairing_bound f u,law.le_value hf,law.le_value hu]

private theorem norm_tangent {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {f : V} (hf : ‖f‖ = 1) (g : V) (r : ℝ) :
    ‖f + r • g‖ ≤ 1 + r*⟪f,g⟫_ℝ + r^2*‖g‖^2/2 := by
  have hs := norm_add_sq_real f (r • g)
  rw [hf,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at hs
  linarith only [hs,sq_nonneg (‖f + r • g‖ - 1)]

theorem euler_deficit {f : H} (hf : ‖f‖ = 1) (g : H) :
    (pairing f g - value J * ⟪f,g⟫_ℝ)^2 ≤ 2 * value J * (value J - J f) * ‖g‖^2 := by
  have hq (r : ℝ) : 0 ≤ (value J * ‖g‖^2 / 2) * (r*r) +
      (value J * ⟪f,g⟫_ℝ - pairing f g) * r + (value J - J f) := by
    have hu := (pairing_le_norm hf (f + r • g)).trans
      (mul_le_mul_of_nonneg_left (norm_tangent hf g r) law.value_pos.le)
    rw [pairing_sum] at hu
    linarith only [hu]
  have hd := discrim_le_zero hq
  unfold discrim at hd
  linarith only [hd]


/-- The Euler residual tends to zero for every bounded sequence of directions,
even when they vary with the maximizing sequence. -/
theorem euler_near {f g : ℕ → H} {B : ℝ} (hf : ∀ n, ‖f n‖ = 1)
    (ht : Tendsto (fun n => J (f n)) atTop (𝓝 (value J))) (hg : ∀ n, ‖g n‖ ≤ B) :
    Tendsto (fun n => pairing (f n) (g n) - value J * ⟪f n,g n⟫_ℝ) atTop (𝓝 0) := by
  have hr : Tendsto (fun n => 2 * value J * (value J - J (f n)) * B^2) atTop (𝓝 0) := by
    simpa only [sub_self,mul_zero,zero_mul] using
      (((ht.const_sub (value J)).const_mul (2*value J)).mul_const (B^2))
  have hs : Tendsto (fun n => (pairing (f n) (g n) - value J * ⟪f n,g n⟫_ℝ)^2)
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hr
      (fun _ => sq_nonneg _) ?_
    intro n
    exact (euler_deficit (hf n) (g n)).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hg n) 2)
      (mul_nonneg (mul_nonneg (by norm_num) law.value_pos.le)
        (sub_nonneg.mpr (law.le_value (hf n)))))
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [Real.sqrt_sq_eq_abs,Real.sqrt_zero,Real.norm_eq_abs] using hs.sqrt

end Strichartz.Free.Variational
