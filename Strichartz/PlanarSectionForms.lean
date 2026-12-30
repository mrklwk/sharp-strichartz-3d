module

public import Strichartz.FreePlanarPairing
import all Strichartz.FreePlanarPairing
public import Strichartz.MultiplierCorrectionReal
import all Strichartz.MultiplierCorrectionReal

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Integrating finite line-valued sections in the planar variable.
Unitarity retains exactly the planar Gram matrix. -/
noncomputable section
open MeasureTheory Real Finset Polynomial
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free
open Lens Gauss.Line.Fock.Basis
set_option maxHeartbeats 1200000

theorem free_plane_pair (p q : PlaneH) (t : ℝ) :
    Integrable (fun x : Plane => conj (planeRep p (t,x))*planeRep q (t,x)) ∧
      (∫ x : Plane, conj (planeRep p (t,x))*planeRep q (t,x))=⟪p,q⟫_ℂ := by
  have he : (fun x : Plane => ⟪Center.freePlaneIso t p x,Center.freePlaneIso t q x⟫_ℂ)=ᵐ[volume]
      fun x => conj (planeRep p (t,x))*planeRep q (t,x) := by
    filter_upwards [Center.freePlaneIso_ae t p,Center.freePlaneIso_ae t q] with x hp hq
    rw [hp,hq,RCLike.inner_apply']
  refine ⟨(L2.integrable_inner (𝕜:=ℂ) (Center.freePlaneIso t p) (Center.freePlaneIso t q)).congr he,?_⟩
  rw [← integral_congr_ae he]
  have h := (Center.freePlaneIso t).inner_map_map p q
  rw [L2.inner_def] at h
  exact h

def finiteSection {ι : Type} (S : Finset ι) (p : ι → PlaneH) (v : ι → LineH)
    (t : ℝ) (x : Plane) : LineH := ∑ i ∈ S, planeRep (p i) (t,x) • v i

theorem finite_section_form {ι κ : Type} (S : Finset ι) (R : Finset κ)
    (p : ι → PlaneH) (q : κ → PlaneH) (v : ι → LineH) (w : κ → LineH)
    (T : LineH →L[ℂ] LineH) (t : ℝ) (x : Plane) :
    ⟪finiteSection S p v t x,T (finiteSection R q w t x)⟫_ℂ=
      ∑ i ∈ S, ∑ j ∈ R, (conj (planeRep (p i) (t,x))*planeRep (q j) (t,x))*
        ⟪v i,T (w j)⟫_ℂ := by
  simp only [finiteSection,map_sum,map_smul,sum_inner,inner_sum,
    inner_smul_left,inner_smul_right,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  ring

theorem plane_section_form {ι κ : Type} (S : Finset ι) (R : Finset κ)
    (p : ι → PlaneH) (q : κ → PlaneH) (v : ι → LineH) (w : κ → LineH)
    (T : LineH →L[ℂ] LineH) (t : ℝ) :
    Integrable (fun x : Plane => ⟪finiteSection S p v t x,T (finiteSection R q w t x)⟫_ℂ) ∧
      (∫ x : Plane, ⟪finiteSection S p v t x,T (finiteSection R q w t x)⟫_ℂ)=
        ∑ i ∈ S, ∑ j ∈ R, ⟪p i,q j⟫_ℂ*⟪v i,T (w j)⟫_ℂ := by
  have hi (i : ι) (j : κ) : Integrable (fun x : Plane =>
      (conj (planeRep (p i) (t,x))*planeRep (q j) (t,x))*⟪v i,T (w j)⟫_ℂ) :=
    (free_plane_pair (p i) (q j) t).1.mul_const _
  simp only [finite_section_form]
  refine ⟨integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j)),?_⟩
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  apply sum_congr rfl
  intro i hi'
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  apply sum_congr rfl
  intro j hj
  erw [integral_mul_const]
  erw [(free_plane_pair (p i) (q j) t).2]

theorem plane_section_orthonormal {ι : Type} (S : Finset ι) (p : ι → PlaneH)
    (hp : Orthonormal ℂ p) (v w : ι → LineH) (T : LineH →L[ℂ] LineH) (t : ℝ) :
    (∫ x : Plane, ⟪finiteSection S p v t x,T (finiteSection S p w t x)⟫_ℂ)=
      ∑ i ∈ S, ⟪v i,T (w i)⟫_ℂ := by
  classical
  rw [(plane_section_form S S p p v w T t).2]
  apply sum_congr rfl
  intro i hi
  rw [sum_eq_single i]
  · rw [inner_self_eq_norm_sq_to_K,hp.norm_eq_one]
    simp
  · intro j hj hij
    rw [hp.inner_eq_zero (Ne.symm hij),zero_mul]
  · exact fun h => (h hi).elim

namespace Gauss.Line.Fock.Basis

def evolvedOperator (P : ℝ[X]) (a c : ℂ) (t : ℝ) : LineH →L[ℂ] LineH :=
  let L := (DimFlow.evolve t).toContinuousLinearEquiv.toContinuousLinearMap
  L.adjoint.comp ((movingPolynomialAct P a c t).comp L)

theorem evolved_form_operator (P : ℝ[X]) (a c : ℂ) (t : ℝ) (f g : LineH) :
    evolvedForm P a c t f g=⟪f,evolvedOperator P a c t g⟫_ℂ := by
  unfold evolvedOperator
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right]
  rfl

end Gauss.Line.Fock.Basis

theorem plane_section_evolved {ι : Type} (S : Finset ι) (p : ι → PlaneH)
    (hp : Orthonormal ℂ p) (v w : ι → LineH) (P : ℝ[X]) (a c : ℂ) (t : ℝ) :
    Integrable (fun x : Plane => evolvedForm P a c t (finiteSection S p v t x)
      (finiteSection S p w t x)) ∧
      (∫ x : Plane, evolvedForm P a c t (finiteSection S p v t x)
        (finiteSection S p w t x))=∑ i ∈ S, evolvedForm P a c t (v i) (w i) := by
  simp only [evolved_form_operator]
  exact ⟨(plane_section_form S S p p v w _ t).1,plane_section_orthonormal S p hp v w _ t⟩

end Strichartz.Free
