module

public import Strichartz.SixPoly
import all Strichartz.SixPoly
public import Strichartz.SixPower
import all Strichartz.SixPower

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Extending the monomial tests to measurable functions of total momentum

The zero frequency supplies an integrable complex density. Fourier uniqueness
extends the cancellation to every integrable test of total momentum. The
closed-span result uses only pairings of two L² vectors. -/
noncomputable section
open MeasureTheory Submodule
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Stability.Six
open ProductL2

variable (p : Pack) (x : p.more.Space) (a b : ℕ)

theorem mon_tensor_ae (c : Phase) :
    ∀ᵐ z ∂p.more.μ, tensor (mon c a b) (p.pure (probe c)) z =
      (zeta z.1 ^ a * conj (zeta z.1)^b) * gaussianChar c (p.more.moment z) := by
  change ∀ᵐ z ∂(V.prod p.μ), tensor (mon c a b) (p.pure (probe c)) z =
      (zeta z.1 ^ a * conj (zeta z.1)^b) * gaussianChar c (momentum z.1 + p.moment z.2)
  filter_upwards [tensor_ae (mon c a b) (p.pure (probe c)),
      Measure.quasiMeasurePreserving_fst.ae (mon_ae c a b),
      Measure.quasiMeasurePreserving_fst.ae (probe_ae c),
      Measure.quasiMeasurePreserving_snd.ae (p.factored c)] with z ht hm hf hg
  rw [ht,hm,hf,hg,gaussianChar_add,mul_assoc]

private def density (z : p.more.α) :=
  conj (x z) * (zeta z.1^a * conj (zeta z.1)^b) * (collisionWeight (p.more.moment z):ℂ)

private theorem density_ae (c : Phase) :
    (fun z => ⟪x z,tensor (mon c a b) (p.pure (probe c)) z⟫_ℂ) =ᵐ[p.more.μ]
    (fun z => density p x a b z * collisionChar c (p.more.moment z)) := by
  filter_upwards [mon_tensor_ae p a b c] with z hz
  rw [hz,RCLike.inner_apply',gaussianChar,collisionChar,density]
  ring

theorem mon_density_integrable :
    Integrable (fun z => conj (x z) * (zeta z.1^a * conj (zeta z.1)^b) *
      (collisionWeight (p.more.moment z):ℂ)) p.more.μ := by
  refine (L2.integrable_inner (𝕜 := ℂ) x (tensor (mon 0 a b) (p.pure (probe 0)))).congr ?_
  filter_upwards [density_ae p x a b 0] with z hz
  rw [hz,collisionChar,inner_zero_right,Complex.ofReal_zero,zero_mul,Complex.exp_zero,mul_one]
  rfl

variable (h : ∀ c : Phase, ⟪x,tensor (mon c a b) (p.pure (probe c))⟫_ℂ = 0)
include h

theorem annihilate_integrable (f : Phase → ℂ) (hf : Measurable f)
    (hi : Integrable (fun z => conj (x z) * (zeta z.1^a * conj (zeta z.1)^b) *
      (collisionWeight (p.more.moment z):ℂ) * f (p.more.moment z)) p.more.μ) :
    (∫ z, conj (x z) * (zeta z.1 ^ a * conj (zeta z.1)^b) *
      (collisionWeight (p.more.moment z):ℂ) * f (p.more.moment z) ∂p.more.μ) = 0 := by
  refine complex_density_unique p.more.measurable (mon_density_integrable p x a b) ?_ hf hi
  intro c
  exact (integral_congr_ae (density_ae p x a b c)).symm.trans (h c)

/-- Without an integrability hypothesis the assertion uses the standard
Bochner convention that the integral of a nonintegrable function is zero. -/
theorem annihilate (f : Phase → ℂ) (hf : Measurable f) :
    (∫ z, conj (x z) * (zeta z.1 ^ a * conj (zeta z.1)^b) *
      (collisionWeight (p.more.moment z):ℂ) * f (p.more.moment z) ∂p.more.μ) = 0 := by
  by_cases hi : Integrable (fun z => density p x a b z * f (p.more.moment z)) p.more.μ
  · exact annihilate_integrable p x a b h f hf hi
  · exact integral_undef hi

/-- In the L² formulation, the Fourier test after dividing out the
positive weight is automatically integrable by Cauchy–Schwarz. -/
theorem annihilate_inner {f : Phase → ℂ} (hf : Measurable f) {y : p.more.Space}
    (hy : ∀ᵐ z ∂p.more.μ, y z =
      (zeta z.1 ^ a * conj (zeta z.1)^b) * f (p.more.moment z)) :
    ⟪x,y⟫_ℂ = 0 := by
  let F := fun v => f v / (collisionWeight v:ℂ)
  have hF : Measurable F := hf.div continuous_collisionWeight.measurable.complex_ofReal
  have he : (fun z => ⟪x z,y z⟫_ℂ) =ᵐ[p.more.μ]
      (fun z => density p x a b z * F (p.more.moment z)) := by
    filter_upwards [hy] with z hz
    have hn : (collisionWeight (p.more.moment z):ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (collisionWeight_pos _).ne'
    rw [hz,RCLike.inner_apply',density,mul_assoc _ (collisionWeight _:ℂ)]
    unfold F
    rw [mul_div_cancel₀ _ hn]
    simp only [mul_assoc]
  refine (integral_congr_ae he).trans ?_
  exact annihilate_integrable p x a b h F hF ((L2.integrable_inner (𝕜 := ℂ) x y).congr he)

omit h in
theorem mon_hull {f : Phase → ℂ} (hf : Measurable f) {y : p.more.Space}
    (hy : ∀ᵐ z ∂p.more.μ, y z =
      (zeta z.1 ^ a * conj (zeta z.1)^b) * f (p.more.moment z)) :
    y ∈ hull (Set.range (fun c : Phase => tensor (mon c a b) (p.pure (probe c)))) := by
  unfold hull
  rw [← orthogonal_orthogonal_eq_closure,mem_orthogonal]
  intro u hu
  refine annihilate_inner p u a b ?_ hf hy
  exact fun c => inner_left_of_mem_orthogonal (subset_span (Set.mem_range_self c)) hu

end Strichartz.Free.Stability.Six
