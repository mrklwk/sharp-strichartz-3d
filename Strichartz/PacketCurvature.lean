module

public import Strichartz.SharpGaussModel
import all Strichartz.SharpGaussModel

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # An orthonormal column of the Gaussian second variation

The finite family can be any orthonormal collection of quadratic, linear
and constant variations. The matrix of the second variation is symmetric
over the complex numbers. Its column bound follows by polarization. -/

noncomputable section
open MeasureTheory Finset
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Gauss

variable {ι : Type*} [Fintype ι]

private def variationForm (m : ι → ι → ℂ) :
    (ι → ℂ) →ₗ[ℂ] (ι → ℂ) →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (fun x y => ∑ i, ∑ j, x i * y j * m i j)
    (by intros; simp only [Pi.add_apply, add_mul, sum_add_distrib])
    (by intros; simp only [Pi.smul_apply, smul_eq_mul, mul_sum, mul_assoc])
    (by intros; simp only [Pi.add_apply, mul_add, add_mul, sum_add_distrib])
    (by
      intro c x y
      simp only [Pi.smul_apply, smul_eq_mul, mul_sum]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring)

private theorem variation_symmetric {m : ι → ι → ℂ} (hm : ∀ i j, m i j = m j i)
    (x y : ι → ℂ) : variationForm m x y = variationForm m y x := by
  change (∑ i, ∑ j, x i * y j * m i j) = ∑ i, ∑ j, y i * x j * m i j
  rw [Finset.sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hm j i, mul_comm (x j)]

private theorem variation_integral (f : R3 → ℂ) (Φ Ψ : ι → R3 → ℂ)
    (hi : ∀ i j, Integrable (fun x => f x * (Φ i x * Ψ j x))) (w v : ι → ℂ) :
    (∫ x, f x * ((∑ i, w i * Φ i x) * ∑ j, v j * Ψ j x)) =
      ∑ i, ∑ j, w i * v j * ∫ x, f x * (Φ i x * Ψ j x) := by
  let F := fun i j x => w i * v j * (f x * (Φ i x * Ψ j x))
  have hf (i j) : Integrable (F i j) := (hi i j).const_mul _
  have he (x) : f x * ((∑ i, w i * Φ i x) * ∑ j, v j * Ψ j x) =
      ∑ i, ∑ j, F i j x := by
    rw [sum_mul_sum]
    simp only [mul_sum, F]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  simp only [he]
  erw [integral_finsetSum univ (fun i _ => integrable_finsetSum univ (fun j _ => hf i j))]
  apply sum_congr rfl
  intro i _
  erw [integral_finsetSum univ (fun j _ => hf i j)]
  apply sum_congr rfl
  intro j _
  exact integral_const_mul _ _

variable [DecidableEq ι] {g v : H}

private theorem variation_mass (Φ : ι → R3 → ℂ)
    (horth : ∀ i j, (∫ x, (↑(‖g x‖^2):ℂ) * (Φ i x * conj (Φ j x))) =
      if i = j then 1 else 0)
    (hi : ∀ i j, Integrable (fun x => (↑(‖g x‖^2):ℂ) * (Φ i x * conj (Φ j x))))
    (w : ι → ℂ) :
    (∫ x, ‖g x‖^2 * ‖∑ i, w i * Φ i x‖^2) = ∑ i, ‖w i‖^2 := by
  apply Complex.ofReal_injective
  erw [← integral_complex_ofReal]
  have h := variation_integral (fun x => (↑(‖g x‖^2):ℂ)) Φ
    (fun i x => conj (Φ i x)) hi w (fun i => conj (w i))
  simp only [← map_mul, ← map_sum, Complex.mul_conj', ← Complex.ofReal_pow] at h
  simp only [Complex.ofReal_mul, Complex.ofReal_sum]
  erw [h]
  simp only [horth]
  simp [Complex.mul_conj']

theorem curvature_column_integrable (hc : Curvature g v) (Φ : ι → R3 → ℂ)
    (hspan : ∀ w : ι → ℂ, ∃ A B : ℂ, ∃ L : R3 →L[ℝ] ℂ, ∀ x : R3,
      (∑ i, w i * Φ i x) = A * (↑‖x‖:ℂ)^2 + L x + B)
    (horth : ∀ i j, (∫ x, (↑(‖g x‖^2):ℂ) * (Φ i x * conj (Φ j x))) =
      if i = j then 1 else 0)
    (hi : ∀ i j, Integrable (fun x => (↑(‖g x‖^2):ℂ) * (Φ i x * conj (Φ j x))))
    (hv : ∀ i j, Integrable (fun x => ⟪v x,g x⟫_ℂ * (Φ i x * Φ j x))) (k : ι) :
    ∑ i, ‖∫ x, ⟪v x,g x⟫_ℂ * (Φ i x * Φ k x)‖^2 ≤ 1 := by
  let m := fun i j => ∫ x, ⟪v x,g x⟫_ℂ * (Φ i x * Φ j x)
  have hm (i j) : m i j = m j i := by
    unfold m
    simp only [mul_comm (Φ i _) (Φ j _)]
  have hB (w : ι → ℂ) : 1 * ‖variationForm m w w‖ ≤ ∑ i, ‖w i‖^2 := by
    obtain ⟨A,B,L,hL⟩ := hspan w
    have he : variationForm m w w = stat g v A B L 2 := by
      unfold stat
      simp only [← hL]
      simp only [pow_two]
      exact (variation_integral (fun x => ⟪v x,g x⟫_ℂ) Φ Φ hv w w).symm
    rw [one_mul, he, ← variation_mass Φ horth hi w]
    simp only [hL]
    exact hc A B L
  let y : ι → ℂ := Pi.single k 1
  have hy : ∑ i, ‖y i‖^2 = 1 := by simp [y, Pi.single_apply, apply_ite]
  have hcol (w : ι → ℂ) : variationForm m w y = ∑ i, w i * m i k := by
    change (∑ i, ∑ j, w i * y j * m i j) = _
    simp [y, Pi.single_apply]
  simpa only [one_pow, one_mul, m] using
    (Polar.column (v := fun i => m i k) (variation_symmetric hm) hB zero_le_one hy hcol)

theorem variation_pair_integrable (hg : Gaussian g) (v : H) (Φ : ι → R3 → ℂ)
    (hspan : ∀ w : ι → ℂ, ∃ A B : ℂ, ∃ L : R3 →L[ℝ] ℂ, ∀ x : R3,
      (∑ i, w i * Φ i x) = A * (↑‖x‖:ℂ)^2 + L x + B) (i j : ι) :
    Integrable (fun x => ⟪v x,g x⟫_ℂ * (Φ i x * Φ j x)) := by
  have h (w : ι → ℂ) : Integrable (fun x => ⟪v x,g x⟫_ℂ * (∑ i, w i * Φ i x)^2) := by
    obtain ⟨A,B,L,hL⟩ := hspan w
    simp only [hL]
    exact statistics_integrable hg v A B L 2 (by decide)
  have hi := h (Pi.single i 1)
  have hj := h (Pi.single j 1)
  have hij := h (Pi.single i 1 + Pi.single j 1)
  simp [Pi.single_apply, Pi.add_apply, add_mul, sum_add_distrib] at hi hj hij
  refine (((hij.sub hi).sub hj).const_mul (1/2:ℂ)).congr ?_
  filter_upwards with x
  simp [Pi.sub_apply]
  ring

theorem variation_conj_integrable (hg : Gaussian g) (Φ : ι → R3 → ℂ)
    (hspan : ∀ w : ι → ℂ, ∃ A B : ℂ, ∃ L : R3 →L[ℝ] ℂ, ∀ x : R3,
      (∑ i, w i * Φ i x) = A * (↑‖x‖:ℂ)^2 + L x + B) (i j : ι) :
    Integrable (fun x => (↑(‖g x‖^2):ℂ) * (Φ i x * conj (Φ j x))) := by
  have hcont (k : ι) : Continuous (Φ k) := by
    obtain ⟨A,B,L,hL⟩ := hspan (Pi.single k 1)
    simp [Pi.single_apply] at hL
    rw [funext hL]
    fun_prop
  refine (variation_pair_integrable hg g Φ hspan i j).mono ?_ ?_
  · have hmg := Lp.aestronglyMeasurable g
    have hΦ : Continuous (fun x => Φ i x * conj (Φ j x)) := by fun_prop
    have hm : AEStronglyMeasurable (fun x => (↑(‖g x‖^2):ℂ)) volume := by fun_prop
    exact hm.mul hΦ.aestronglyMeasurable
  · filter_upwards with x
    simp only [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow, norm_mul, Complex.norm_conj]
    exact le_of_eq rfl

theorem curvature_column (hg : Gaussian g) (hc : Curvature g v) (Φ : ι → R3 → ℂ)
    (hspan : ∀ w : ι → ℂ, ∃ A B : ℂ, ∃ L : R3 →L[ℝ] ℂ, ∀ x : R3,
      (∑ i, w i * Φ i x) = A * (↑‖x‖:ℂ)^2 + L x + B)
    (horth : ∀ i j, (∫ x, (↑(‖g x‖^2):ℂ) * (Φ i x * conj (Φ j x))) =
      if i = j then 1 else 0) (k : ι) :
    ∑ i, ‖∫ x, ⟪v x,g x⟫_ℂ * (Φ i x * Φ k x)‖^2 ≤ 1 :=
  curvature_column_integrable hc Φ hspan horth (variation_conj_integrable hg Φ hspan)
    (variation_pair_integrable hg v Φ hspan) k

end Strichartz.Free.Gauss
