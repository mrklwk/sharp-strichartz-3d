module

public import Strichartz.WeightedLowActualIntegral
import all Strichartz.WeightedLowActualIntegral
public import Strichartz.SpectralNextHigh
import all Strichartz.SpectralNextHigh

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The high-degree bound acts on the actual Cartesian tensor subspace,
so it can be applied after a finite angular change of coordinates. -/
noncomputable section
open MeasureTheory Real Finset
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Gauss.Signed.Coordinates.WeightedHigh
open ProductL2 Line.Fock.Basis Line.Fock.Basis.SpectralNext WeightedLow

def cartPlane (n : ℕ × ℕ) : PlaneH :=
  Cube.separatedInput (Line.Fock.Basis.standard n.1) (Line.Fock.Basis.standard n.2)

def cartTensor (n : Index) : TensorH := tensor (cartPlane n.1) (cartPlane n.2)

theorem cartPlane_orthonormal : Orthonormal ℂ cartPlane :=
  (tensor_orthonormal Line.Fock.Basis.standard.orthonormal
    Line.Fock.Basis.standard.orthonormal).comp_linearIsometry Cube.joinL2.toLinearIsometry

theorem cartTensor_orthonormal : Orthonormal ℂ cartTensor :=
  tensor_orthonormal cartPlane_orthonormal cartPlane_orthonormal

theorem cartPlane_entry (n m : ℕ × ℕ) :
    ⟪cartPlane n,gaussianAct (cartPlane m)⟫_ℂ=(5/3:ℂ)*entry₂ Polynomial.X n m := by
  rw [cartPlane,cartPlane,gaussian_pair_inner,polynomial_act_entry,polynomial_act_entry]
  simp only [entry₂]
  ring

theorem cartTensor_entry (n m : Index) :
    ⟪cartTensor n,gaussianPairAct (cartTensor m)⟫_ℂ=(25/9:ℂ)*entry Polynomial.X n m := by
  rw [cartTensor,cartTensor,gaussian_tensor_inner,cartPlane_entry,cartPlane_entry]
  unfold entry
  ring

def cartSum (S : Finset Index) (c : Index → ℂ) : TensorH := ∑ n ∈ S,c n • cartTensor n

theorem cartSum_norm (S : Finset Index) (c : Index → ℂ) :
    ‖cartSum S c‖^2=∑ n ∈ S,‖c n‖^2 := by
  rw [@norm_sq_eq_re_inner ℂ]
  change (⟪∑ n ∈ S,c n • cartTensor n,∑ n ∈ S,c n • cartTensor n⟫_ℂ).re=_
  rw [cartTensor_orthonormal.inner_sum]
  simp only [Complex.conj_mul',Complex.re_sum,←Complex.ofReal_pow,Complex.ofReal_re]

theorem cartSum_block (S : Finset Index) (c : Index → ℂ) (N : ℕ)
    (hN : ∀ n ∈ S,degree n=N) :
    (⟪cartSum S c,gaussianPairAct (cartSum S c)⟫_ℂ).re=blockForm S c := by
  unfold cartSum
  rw [sum_inner]
  simp only [map_sum,map_smul,inner_sum,inner_smul_left,inner_smul_right,mul_sum,
    Complex.re_sum,blockForm]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  rw [cartTensor_entry,equal_degree_entry i j ((hN i hi).trans (hN j hj).symm)]
  norm_num [Complex.mul_re,Complex.mul_im]
  ring

theorem cartSum_high (S : Finset Index) (c : Index → ℂ) (N : ℕ)
    (hN : ∀ n ∈ S,degree n=N) (hhigh : 21≤N) :
    (⟪cartSum S c,gaussianPairAct (cartSum S c)⟫_ℂ).re≤(3/10:ℝ)*‖cartSum S c‖^2 := by
  rw [cartSum_block S c N hN,cartSum_norm]
  have hh := normalized_moment_high_block S N hN hhigh c (a:=1) (by norm_num)
  rw [normalized_moment_block S N hN c (by norm_num)] at hh
  exact hh

def degreeSpace (N : ℕ) : Submodule ℂ TensorH :=
  Submodule.span ℂ (cartTensor '' {n : Index | degree n=N})

theorem degreeSpace_high {N : ℕ} (hN : 21≤N) {f : TensorH} (hf : f∈degreeSpace N) :
    (⟪f,gaussianPairAct f⟫_ℂ).re≤(3/10:ℝ)*‖f‖^2 := by
  obtain ⟨c,hc,he⟩ := (Finsupp.mem_span_image_iff_linearCombination ℂ).mp hf
  have he' : cartSum c.support c=f := by
    simpa only [Finsupp.linearCombination_apply,Finsupp.sum,cartSum] using he
  rw [←he']
  exact cartSum_high c.support c N (fun n hn => hc hn) hN

end Strichartz.Free.Gauss.Signed.Coordinates.WeightedHigh
