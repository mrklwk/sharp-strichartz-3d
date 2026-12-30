module

public import Strichartz.SphBase
import all Strichartz.SphBase

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Applying a linear functional to a Gram kernel

No positivity of the functional or continuity of the feature map is required. -/
noncomputable section
open Finset
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Gauss.Zonal

def SphereMean.contract (μ : SphereMean) (K : R3 → R3 → ℝ) (f g : V) :=
  μ.m (fun x => f x * μ.m (g * K x))

variable {ι A B : Type} [Fintype ι]

private theorem pull_vec (F : A → ι → ℝ) (u : R3 → A) (f : V) (a : A) (μ : SphereMean) :
    μ.m (fun x => f x * ∑ i, F (u x) i * F a i) =
    ∑ i, μ.m (fun x => f x * F (u x) i) * F a i := by
  rw [show (fun x => f x * ∑ i, F (u x) i * F a i) =
    ∑ i, (F a i) • (fun x => f x * F (u x) i) by
      ext x; simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_sum]
      exact sum_congr rfl fun i _ => by ring, map_sum]
  exact sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul,mul_comm]

theorem SphereMean.contract_vec (μ : SphereMean) (F : A → ι → ℝ) (u : R3 → A)
    (f g : V) :
    μ.contract (fun x y => ∑ i, F (u x) i * F (u y) i) f g =
    ∑ i, μ.m (fun x => f x * F (u x) i) * μ.m (fun y => g y * F (u y) i) := by
  have he (x : R3) : μ.m (g * fun y => ∑ i, F (u x) i * F (u y) i) =
      ∑ i, μ.m (fun y => g y * F (u y) i) * F (u x) i := by
    rw [← pull_vec]
    congr 1
    ext y
    simp [mul_comm]
  unfold contract
  simp only [he]
  rw [show (fun x => f x * ∑ i, μ.m (fun y => g y * F (u y) i) * F (u x) i) =
      ∑ i, μ.m (fun y => g y * F (u y) i) • (fun x => f x * F (u x) i) by
        ext x; simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_sum]
        exact sum_congr rfl fun i _ => by ring,map_sum]
  exact sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul,mul_comm]

theorem cross_vec (S : Finset A) (a : A → ℂ) (T : Finset B) (b : B → ℂ)
    (F : A → ι → ℝ) (G : B → ι → ℝ) :
    (bracket S a T b (fun x y => ∑ i, F x i * G y i))^2 ≤
    bracket S a S a (fun x y => ∑ i, F x i * F y i) *
    bracket T b T b (fun x y => ∑ i, G x i * G y i) := by
  rw [gram_bracket,gram_bracket,gram_bracket]
  generalize vec S a F = x
  generalize vec T b G = y
  have hxy := (Complex.abs_re_le_norm ⟪x,y⟫_ℂ).trans (norm_inner_le_norm x y)
  have hx : (⟪x,x⟫_ℂ).re = ‖x‖^2 := (@InnerProductSpace.norm_sq_eq_re_inner ℂ _ _ _ _ x).symm
  have hy : (⟪y,y⟫_ℂ).re = ‖y‖^2 := (@InnerProductSpace.norm_sq_eq_re_inner ℂ _ _ _ _ y).symm
  rw [hx,hy,← mul_pow,← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) hxy 2

theorem Gram.functional (μ : SphereMean) {K : B → B → ℝ} (h : Gram K)
    (S : Finset A) (a : A → ℂ) (T : Finset B) (b : B → ℂ)
    (u : R3 → B) (f : A → V) :
    (bracket S a T b (fun x y => μ.m (fun w => f x w * K (u w) y)))^2 ≤
    bracket S a S a (fun x y => μ.contract (fun v w => K (u v) (u w)) (f x) (f y)) *
    bracket T b T b K := by
  obtain ⟨κ,hk,F,hf⟩ := h
  rw [show K = _ from funext fun x => funext fun y => hf x y]
  simp only [pull_vec, SphereMean.contract_vec]
  exact cross_vec S a T b (fun x i => μ.m (fun w => f x w * F (u w) i)) F

end Strichartz.Free.Gauss.Zonal
