module

public import Strichartz.ProjectFactorPick
import all Strichartz.ProjectFactorPick
public import Strichartz.ProjectFactorDistribution
import all Strichartz.ProjectFactorDistribution

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # A Fock-level version of the line concentration bound
The entire function A used here includes the factor 1/√b.
The hypotheses on regular levels are stated explicitly. -/
noncomputable section
open MeasureTheory Real Set
open scoped ComplexConjugate
namespace Strichartz.Projection.Model

def overlap (A : ℂ → ℂ) (z : ℂ) := exp (-‖z‖^2)*‖A z‖^2
def center (A : ℂ → ℂ) (z w : ℂ) :=
  Complex.exp (-((‖z‖:ℂ)^2)/2-w*conj z)*A (w+z)

theorem overlap_pos (A : ℂ → ℂ) (z : ℂ) : 0 ≤ overlap A z :=
  mul_nonneg (exp_pos _).le (sq_nonneg _)

theorem center_norm (A : ℂ → ℂ) (z w : ℂ) :
    ‖center A z w‖^2 = exp (‖w‖^2)*overlap A (w+z) := by
  rw [center,norm_mul,mul_pow,Complex.norm_exp,← exp_natCast_mul,
    overlap,← mul_assoc,← exp_add]
  congr 2
  rw [Complex.sq_norm (w+z),Complex.normSq_add,
    Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq]
  simp only [Complex.sub_re,Complex.div_ofNat_re,Complex.neg_re,
    ← Complex.ofReal_pow,Complex.ofReal_re,Nat.cast_ofNat]
  ring

theorem center_deriv {A : ℂ → ℂ} (ha : Differentiable ℂ A) {z : ℂ} (hz : A z ≠ 0) :
    deriv (center A z) 0 / center A z 0 = deriv A z / A z - conj z := by
  have h := hasDerivAt_id' (0:ℂ)
  have hA := (ha (0+z)).hasDerivAt.comp 0 (h.add_const z)
  have hd := ((h.mul_const (conj z)).const_sub (-((‖z‖:ℂ)^2)/2)).cexp.mul hA
  have hd' : HasDerivAt (center A z) _ 0 := hd
  rw [hd'.deriv,center]
  simp only [Function.comp_apply,zero_add,zero_mul,sub_zero,mul_one,one_mul]
  have he := Complex.exp_ne_zero (-((‖z‖:ℂ)^2)/2)
  field_simp
  ring

theorem fock_derivative {A : ℂ → ℂ} {x : ℝ} {z : ℂ} (hx : 0 < x) (hx' : x < 1)
    (ha : Differentiable ℂ A) (hb : ∀ w, overlap A w ≤ 1)
    (hz : overlap A z = x*exp (1-x)) :
    x * ‖deriv A z / A z - conj z‖^2 ≤ (1-x)^2 := by
  have hn : A z ≠ 0 := by
    intro h
    have hp : 0 < overlap A z := hz.symm ▸ mul_pos hx (exp_pos _)
    simp [overlap,h] at hp
  rw [← center_deriv ha hn]
  apply log_deriv_bound hx hx'
  · unfold center
    fun_prop
  · intro w
    rw [center_norm]
    exact mul_le_of_le_one_right (exp_pos _).le (hb _)
  · simpa only [center_norm,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),
      exp_zero,one_mul,zero_add] using hz

/-- Geometric data for the regular levels. The first two perimeter inequalities
are isoperimetry and Cauchy–Schwarz after applying the flux identity.
The last hypothesis asks for a point on the level where the squared
half-log-gradient is at least the ratio of area to reciprocal flux. -/
structure Geometry (σ : Measure ℂ) (A : ℂ → ℂ) (ρ : ℝ → ℝ) : Prop where
  diff : ∀ x y, 0 < x → x ≤ y → y < 1 →
    IntegrableOn ρ (Ioc x y) ∧ (∫ t in Ioc x y, ρ t) =
      levels σ (overlap A) x - levels σ (overlap A) y
  regular : ∀ᵐ x ∂volume.restrict (Ioo 0 1), let m := levels σ (overlap A) x
    0 < m → ∃ P H : ℝ, ρ x * level x = H * jac x ∧
      4*m ≤ P^2 ∧ P^2 ≤ 4*m * H ∧
      (u < x → ∃ z, overlap A z = level x ∧ m ≤ H * ‖deriv A z / A z - conj z‖^2)

theorem fock_bound {A : ℂ → ℂ} {σ : Measure ℂ} {ρ : ℝ → ℝ}
    (ha : Differentiable ℂ A) (hb : ∀ w, overlap A w ≤ 1)
    (hn : (∫ z, overlap A z ∂σ) = 1/b) (hg : Geometry σ A ρ) :
    2*b^2*(∫ z, (overlap A z)^2 ∂σ) < 468/1000 := by
  have hi : Integrable (overlap A) σ := by
    by_contra h
    rw [integral_undef h] at hn
    norm_num [b] at hn
  apply overlap_bound (ρ := ρ) (overlap_pos A) hb hn
  refine ⟨?_,hg.diff,?_⟩
  · intro x hx y hy h
    have hl := level_mono (Ioo_subset_Ioc_self hx) (Ioo_subset_Ioc_self hy) h
    exact measureReal_mono (fun z hz => hl.trans hz) (hi.measure_ge_lt_top (level_pos hx.1)).ne
  filter_upwards [hg.regular,ae_restrict_mem measurableSet_Ioo] with x hx ht
  intro hm
  obtain ⟨P,H,he,hP,hH,hz⟩ := hx hm
  refine ⟨P,H,he,hP,hH,?_⟩
  intro hu
  have hn : 0 ≤ H := by
    apply le_of_mul_le_mul_left _ (mul_pos (by norm_num : (0:ℝ)<4) hm)
    rw [mul_zero]
    exact (sq_nonneg _).trans hH
  obtain ⟨z,hz',hm'⟩ := hz hu
  rw [level,if_neg hu.not_ge] at hz'
  have hf := fock_derivative ht.1 ht.2 ha hb hz'
  apply (mul_le_mul_of_nonneg_left hm' ht.1.le).trans
  rw [mul_left_comm,mul_comm ((1-x)^2)]
  exact mul_le_mul_of_nonneg_left hf hn

end Strichartz.Projection.Model
