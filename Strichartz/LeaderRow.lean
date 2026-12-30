module

public import Strichartz.Leader
import all Strichartz.Leader

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # The projections onto a row and column of a planar state -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Row
open ProductL2

abbrev E := LineH
abbrev K := Lp ℂ 2 (Measure.prod (volume : Measure ℝ) (volume : Measure ℝ))

def row (e : E) : E →L[ℂ] K :=
  (tensorMap volume volume e).mkContinuous ‖e‖ (fun y => (norm_tensor e y).le)
def col (v : E) : E →L[ℂ] K :=
  ((tensorMap volume volume).flip v).mkContinuous ‖v‖ (fun x => (norm_tensor x v).trans_le (mul_comm _ _).le)

theorem row_apply (e v : E) : row e v = tensor e v := rfl
theorem col_apply (v e : E) : col v e = tensor e v := rfl

def A (p : K) (e : E) := (row e).adjoint p
def B (p : K) (v : E) := (col v).adjoint p
def W (p : K) (e v : E) := ‖A p e‖^2 + ‖B p v‖^2
theorem inner_A (p : K) (e y : E) : ⟪A p e,y⟫_ℂ = ⟪p,tensor e y⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_left _ _ _
theorem inner_B (p : K) (v x : E) : ⟪B p v,x⟫_ℂ = ⟪p,tensor x v⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_left _ _ _
theorem A_inner (p : K) (e y : E) : ⟪y,A p e⟫_ℂ = ⟪tensor e y,p⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_right _ _ _
theorem B_inner (p : K) (v x : E) : ⟪x,B p v⟫_ℂ = ⟪tensor x v,p⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_right _ _ _

theorem sq (x : K) : ⟪x,x⟫_ℂ = ((‖x‖^2 : ℝ) : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K,Complex.ofReal_pow]; rfl
theorem sqE (x : E) : ⟪x,x⟫_ℂ = ((‖x‖^2 : ℝ) : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K,Complex.ofReal_pow]; rfl

variable {ι : Type} {e v : ι → E} {p q : K}

theorem weight_sum (s : Finset ι) (hp : ‖p‖ = 1)
    (he : Orthonormal ℂ e) (hv : Orthonormal ℂ v) :
    ∑ i ∈ s, W p (e i) (v i) ≤ 2 := by
  classical
  let g := ∑ i ∈ s, tensor (e i) (A p (e i))
  let f := ∑ i ∈ s, tensor (B p (v i)) (v i)
  have h (x : K) (m : ℝ) (h₁ : ⟪x,x⟫_ℂ = m) (h₂ : ⟪p,x⟫_ℂ = m) : m ≤ 1 := by
    have hr : ‖x‖^2 = m := Complex.ofReal_injective ((sq x).symm.trans h₁)
    have hl := sq_nonneg ‖p-x‖
    rw [norm_sub_sq (𝕜:=ℂ),hp,hr,h₂] at hl
    change 0 ≤ 1^2-2*m+m at hl
    linarith only [hl]
  unfold W
  rw [Finset.sum_add_distrib,show (2:ℝ) = 1+1 by norm_num]
  refine add_le_add (h g _ ?_ ?_) (h f _ ?_ ?_)
  · unfold g
    rw [sum_inner,Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [inner_sum,Finset.sum_eq_single_of_mem i hi]
    · rw [sq,norm_tensor,he.norm_eq_one,one_mul]
    · intro j _ hj
      rw [inner_tensor,he.2 hj.symm,zero_mul]
  · unfold g
    rw [inner_sum,Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun i _ => (inner_A _ _ _).symm.trans (sqE _)
  · unfold f
    rw [sum_inner,Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [inner_sum,Finset.sum_eq_single_of_mem i hi]
    · rw [sq,norm_tensor,hv.norm_eq_one,mul_one]
    · intro j _ hj
      rw [inner_tensor,hv.2 hj.symm,mul_zero]
  · unfold f
    rw [inner_sum,Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun i _ => (inner_B _ _ _).symm.trans (sqE _)

def L (p q r x : K) : ℂ :=
  ⟪tensor p q, swap (tensor x r)⟫_ℂ + ⟪tensor p q, swap (tensor r x)⟫_ℂ

theorem L_tensor (p x : K) (a b c d : E) :
    L p (tensor a b) (tensor c d) x =
      ⟪a,c⟫_ℂ*⟪tensor (B p d) b,x⟫_ℂ + ⟪b,d⟫_ℂ*⟪tensor a (A p c),x⟫_ℂ := by
  have ht := continuous_tensor (volume.prod volume : Measure (ℝ × ℝ)) (volume.prod volume : Measure (ℝ × ℝ))
  have h₁ : Continuous (fun z : K => swap (tensor z (tensor c d))) :=
    (swapMap volume volume).continuous.comp (ht.comp (continuous_id.prodMk continuous_const))
  have h₂ : Continuous (fun z : K => swap (tensor (tensor c d) z)) :=
    (swapMap volume volume).continuous.comp (ht.comp (continuous_const.prodMk continuous_id))
  apply (system (volume : Measure ℝ) (volume : Measure ℝ)).total_elim
    (fun z => L p (tensor a b) (tensor c d) z =
      ⟪a,c⟫_ℂ*⟪tensor (B p d) b,z⟫_ℂ + ⟪b,d⟫_ℂ*⟪tensor a (A p c),z⟫_ℂ)
  · unfold L
    exact isClosed_eq ((continuous_const.inner h₁).add (continuous_const.inner h₂))
      ((continuous_const.mul (continuous_const.inner continuous_id)).add
        (continuous_const.mul (continuous_const.inner continuous_id)))
  · intro u w
    rw [L,swap_tensor,swap_tensor]
    simp only [inner_tensor,inner_B,inner_A]
    ring
  · simp [L,swap,← tensorMap_apply]
  · intro x y h₁ h₂
    simp only [L,swap,← tensorMap_apply,map_add,LinearMap.add_apply,inner_add_right] at *
    linear_combination h₁ + h₂
  · intro u x h
    simp only [L,swap,← tensorMap_apply,map_smul,LinearMap.smul_apply,inner_smul_right] at *
    linear_combination u*h

end Strichartz.Free.Row
