module

public import Strichartz.WeightedLowTensor
import all Strichartz.WeightedLowTensor

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The exact low-block certificates now apply to actual functions:
finite tensor sums in one signed angular sector. -/
noncomputable section
open MeasureTheory Real Finset
open scoped ComplexConjugate InnerProductSpace
namespace Strichartz.Free.Gauss.Signed.Coordinates.WeightedLow
open ProductL2
open Projection.Schur.WeightedLow (indices tensorForm)

variable {p : PlaneH} {hp : Width (1:ℂ) p} (w : Coordinates hp)

theorem radial_modes_orthonormal (l : ℕ) (s : Fin 2) (hs : ¬(l=0 ∧ s=1)) :
    Orthonormal ℂ (fun i : ℕ => w.modes (i,l,s)) := by
  constructor
  · intro i
    exact Angular.occupied_norm _ _ w.norm (i,l,s) hs
  · intro i j hij
    exact Angular.orthogonal hp.2.1 w.c w.d w.norm (i,l,s) (j,l,s)
      (fun h => hij (congrArg Prod.fst h))

theorem tensor_modes_orthonormal (H l : ℕ) (s : Fin 2) (hs : ¬(l=0 ∧ s=1)) :
    Orthonormal ℂ (tensorMode w H l s) := by
  have ho := radial_modes_orthonormal w l s hs
  constructor
  · intro i
    rw [tensorMode,norm_tensor,ho.1,ho.1,one_mul]
  · intro i j hij
    rw [tensorMode,tensorMode,inner_tensor,ho.2 hij,zero_mul]

def tensorBlock (H l : ℕ) (s : Fin 2) (b : ℕ → ℂ) : TensorH :=
  ∑ i ∈ indices H l,b i • tensorMode w H l s i

theorem tensor_block_norm (H l : ℕ) (s : Fin 2) (hs : ¬(l=0 ∧ s=1)) (b : ℕ → ℂ) :
    ‖tensorBlock w H l s b‖^2=∑ i ∈ indices H l,‖b i‖^2 := by
  have he : ⟪tensorBlock w H l s b,tensorBlock w H l s b⟫_ℂ =
      ∑ i ∈ indices H l,conj (b i)*b i :=
    (tensor_modes_orthonormal w H l s hs).inner_sum b b (indices H l)
  have hr := congrArg (fun z : ℂ => RCLike.re z) he
  rw [← norm_sq_eq_re_inner] at hr
  simpa only [RCLike.re_eq_complex_re,Complex.re_sum,Complex.conj_mul',
    ← Complex.ofReal_pow,Complex.ofReal_re] using hr

theorem tensor_block_gram (hc : w.c=0) (hd : w.d=0)
    (H l : ℕ) (s : Fin 2) (hs : ¬(l=0 ∧ s=1)) (b : ℕ → ℂ) :
    (⟪tensorBlock w H l s b,gaussianPairAct (tensorBlock w H l s b)⟫_ℂ).re=
      tensorForm H l b := by
  unfold tensorBlock
  rw [sum_inner]
  simp only [map_sum,map_smul,inner_sum,inner_smul_left,inner_smul_right,
    mul_sum,Complex.re_sum,tensorForm]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  rw [gaussian_tensor_entry w hc hd H l i j s hs]
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem actual_tensor_block_bound (hc : w.c=0) (hd : w.d=0)
    {H l : ℕ} (h : 2*H+2*l≤20) (s : Fin 2) (hs : ¬(l=0 ∧ s=1)) (b : ℕ → ℂ) :
    (⟪tensorBlock w H l s b,gaussianPairAct (tensorBlock w H l s b)⟫_ℂ).re≤
      (29/100:ℝ)*‖tensorBlock w H l s b‖^2 := by
  rw [tensor_block_gram w hc hd H l s hs,tensor_block_norm w H l s hs]
  exact Projection.Schur.WeightedLow.quadratic_bound_total_degree h b

end Strichartz.Free.Gauss.Signed.Coordinates.WeightedLow
