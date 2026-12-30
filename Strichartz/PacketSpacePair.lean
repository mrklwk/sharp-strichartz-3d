module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import all Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Gaussian integral with two independent complex linear terms

Using orthonormal coordinates allows the two directions to be real vectors,
with arbitrary and unrelated complex coefficients. -/

noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace
namespace Strichartz.Free.Gauss

variable {ι : Type*} [Fintype ι]

private theorem euc_dot (u v : EuclideanSpace ℝ ι) :
    ∑ i, (↑(u i) : ℂ) * ↑(v i) = (↑⟪u,v⟫_ℝ : ℂ) := by
  simp only [PiLp.inner_apply, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (↑(u i) : ℂ) * ↑(v i) = ↑((v i) * (u i))
  rw [mul_comm, Complex.ofReal_mul]

private theorem euc_sq (u : EuclideanSpace ℝ ι) :
    ∑ i, (↑(u i) : ℂ) ^ 2 = (↑‖u‖ : ℂ) ^ 2 := by
  simp only [pow_two, euc_dot, real_inner_self_eq_norm_sq, Complex.ofReal_mul]

private theorem euc_coeffs (u v : EuclideanSpace ℝ ι) (z w : ℂ) :
    ∑ i, (-(↑(u i) : ℂ) * z - ↑(v i) * w) ^ 2 =
      z^2 * (↑‖u‖:ℂ)^2 + w^2 * (↑‖v‖:ℂ)^2 + 2*z*w*(↑⟪u,v⟫_ℝ:ℂ) := by
  rw [← euc_sq, ← euc_sq v, ← euc_dot]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem euc_linear (u v : EuclideanSpace ℝ ι) (z w : ℂ) (x : ι → ℝ) :
    ∑ i, (-(↑(u i) : ℂ) * z - ↑(v i) * w) * ↑(x i) =
      -(↑⟪WithLp.toLp 2 x,u⟫_ℝ:ℂ)*z - ↑⟪WithLp.toLp 2 x,v⟫_ℝ*w := by
  rw [← euc_dot, ← euc_dot]
  simp only [← Finset.sum_neg_distrib, Finset.sum_mul, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

set_option backward.isDefEq.respectTransparency false in
theorem cexp_pair (r t : V) {b : ℂ} (hb : 0 < b.re) (z w : ℂ) :
    Integrable (fun x : V => Complex.exp (-b * (↑‖x‖:ℂ)^2 -
      (↑⟪x,r⟫_ℝ:ℂ)*z - (↑⟪x,t⟫_ℝ:ℂ)*w)) ∧
    (∫ x : V, Complex.exp (-b * (↑‖x‖:ℂ)^2 -
      (↑⟪x,r⟫_ℝ:ℂ)*z - (↑⟪x,t⟫_ℝ:ℂ)*w)) =
      (∫ x : V, Complex.exp (-b * (↑‖x‖:ℂ)^2)) *
        Complex.exp ((z^2 * (↑‖r‖:ℂ)^2 + w^2 * (↑‖t‖:ℂ)^2 +
          2*z*w*(↑⟪r,t⟫_ℝ:ℂ)) / (4*b)) := by
  let n := Module.finrank ℝ V
  let e := (stdOrthonormalBasis ℝ V).repr.symm
  let c := fun i => -(↑(e.symm r i) : ℂ) * z - ↑(e.symm t i) * w
  have hc : ∑ i, c i ^ 2 =
      z^2 * (↑‖r‖:ℂ)^2 + w^2 * (↑‖t‖:ℂ)^2 + 2*z*w*(↑⟪r,t⟫_ℝ:ℂ) := by
    unfold c
    rw [euc_coeffs, e.symm.norm_map, e.symm.norm_map, e.symm.inner_map_map]
  have hf (x : Fin n → ℝ) :
      Complex.exp (-b * (↑‖e (WithLp.toLp 2 x)‖:ℂ)^2 -
        (↑⟪e (WithLp.toLp 2 x),r⟫_ℝ:ℂ)*z - (↑⟪e (WithLp.toLp 2 x),t⟫_ℝ:ℂ)*w) =
      Complex.exp (-b * ∑ i, (↑(x i):ℂ)^2 + ∑ i, c i * ↑(x i)) := by
    unfold c
    rw [euc_linear, e.norm_map, e.inner_map_eq_flip, e.inner_map_eq_flip,
      ← euc_sq]
    congr 1
    ring
  rw [GaussianFourier.integral_cexp_neg_mul_sq_norm hb,
    ← e.measurePreserving.integrable_comp_emb e.toHomeomorph.measurableEmbedding,
    ← e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding,
    ← (PiLp.volume_preserving_toLp (Fin n)).integrable_comp_emb
      (MeasurableEquiv.toLp 2 _).measurableEmbedding,
    ← (PiLp.volume_preserving_toLp (Fin n)).integral_comp
      (MeasurableEquiv.toLp 2 _).measurableEmbedding]
  simp only [Function.comp_def, hf]
  refine ⟨GaussianFourier.integrable_cexp_neg_mul_sum_add hb c, ?_⟩
  rw [GaussianFourier.integral_cexp_neg_mul_sum_add hb c, hc, Fintype.card_fin]

end Strichartz.Free.Gauss
