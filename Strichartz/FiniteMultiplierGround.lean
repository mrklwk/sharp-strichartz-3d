module

public import Strichartz.FiniteMultiplierFlow
import all Strichartz.FiniteMultiplierFlow
public import Strichartz.RemainderCrossTerm
import all Strichartz.RemainderCrossTerm

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The exact planar terms after removing the ground state from an
orthonormal line family. -/
noncomputable section
open MeasureTheory Real Polynomial Finset
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free
open Lens ProductL2 Gauss.Line.Fock Gauss.Line.Fock.Basis Strichartz.Schmidt.Replace
set_option maxHeartbeats 1600000

theorem finite_scalar_free {ι : Type} (S : Finset ι) (p : ι → PlaneH) (b : ι → ℂ) :
    planeRep (∑ i ∈ S,b i • p i)=ᵐ[volume] fun z : ℝ × Plane => finiteScalar S p b z.1 z.2 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have h := planeRep_smul (0:ℂ) (0:PlaneH)
    simpa only [Finset.sum_empty,finiteScalar,zero_smul,zero_mul] using h
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi]
    filter_upwards [planeRep_add (b i • p i) (∑ j ∈ S,b j • p j),planeRep_smul (b i) (p i),ih]
      with z ha hs ht
    rw [ha,hs,ht]
    simp only [finiteScalar,Finset.sum_insert hi]
    ring

theorem finite_scalar_weighted {ι : Type} (S : Finset ι) (g : PlaneH)
    (p : ι → PlaneH) (b : ι → ℂ) :
    (∫ z : ℝ × Plane,4*‖planeRep g z‖^2*‖finiteScalar S p b z.1 z.2‖^2)=
      ‖pairProj (Collision.generators Plane₂) g (∑ i ∈ S,b i • p i)‖^2 := by
  rw [← (free_planar_fourth g (∑ i ∈ S,b i • p i)).2]
  apply integral_congr_ae
  filter_upwards [finite_scalar_free S p b] with z hz
  rw [hz]

variable {a : ℂ} (ha : 0 < a.re) (c : ℂ)

theorem ground_rest_section {ι : Type} (S : Finset ι) (p : ι → PlaneH)
    (v : ι → LineH) (z : ℝ × Plane) :
    groundRest ha c (finiteSection S p v z.1 z.2)=
      finiteSection S p (fun i => groundRest ha c (v i)) z.1 z.2 := by
  simp only [groundRest,finiteSection,inner_sum,inner_smul_right,Finset.sum_smul,
    Finset.sum_sub_distrib,smul_sub,mul_smul]

theorem ground_rest_smul (α : ℂ) (v : LineH) :
    groundRest ha c (α • v)=α • groundRest ha c v := by
  simp only [groundRest,inner_smul_right,smul_sub,mul_smul]

theorem section_orthonormal_norm {ι : Type} (S : Finset ι) (p : ι → PlaneH)
    (v : ι → LineH) (hv : Orthonormal ℂ v) (coeff : ι → ℂ) (z : ℝ × Plane) :
    ‖finiteSection S p (fun i => coeff i • v i) z.1 z.2‖^2=
      ∑ i ∈ S,‖coeff i‖^2*‖planeRep (p i) z‖^2 := by
  have h := hv.orthogonalFamily.norm_sum (fun i => planeRep (p i) z*coeff i) S
  change ‖∑ i ∈ S,(planeRep (p i) z*coeff i) • v i‖^2=_ at h
  simp only [finiteSection,smul_smul]
  rw [h]
  apply sum_congr rfl
  intro i hi
  rw [norm_mul,mul_pow,mul_comm]

theorem section_ground_pair {ι : Type} (S : Finset ι) (p : ι → PlaneH)
    (v : ι → LineH) (coeff : ι → ℂ) (z : ℝ × Plane) :
    ⟪unitPacket ha c,finiteSection S p (fun i => coeff i • v i) z.1 z.2⟫_ℂ=
      finiteScalar S p (fun i => coeff i*⟪unitPacket ha c,v i⟫_ℂ) z.1 z.2 := by
  simp only [finiteSection,finiteScalar,inner_sum,inner_smul_right]

theorem section_ground_rest_norm {ι : Type} (S : Finset ι) (p : ι → PlaneH)
    (v : ι → LineH) (hv : Orthonormal ℂ v) (coeff : ι → ℂ) (z : ℝ × Plane) :
    ‖finiteSection S p (fun i => coeff i • groundRest ha c (v i)) z.1 z.2‖^2=
      (∑ i ∈ S,‖coeff i‖^2*‖planeRep (p i) z‖^2)-
        ‖finiteScalar S p (fun i => coeff i*⟪unitPacket ha c,v i⟫_ℂ) z.1 z.2‖^2 := by
  have h := ground_rest_norm ha c (finiteSection S p (fun i => coeff i • v i) z.1 z.2)
  simpa only [ground_rest_section,ground_rest_smul,section_orthonormal_norm S p v hv coeff z,
    section_ground_pair] using h

theorem weighted_ground_rest {ι : Type} (S : Finset ι) (g : PlaneH)
    (p : ι → PlaneH) (v : ι → LineH) (hv : Orthonormal ℂ v) (coeff : ι → ℂ) :
    (∫ z : ℝ × Plane,4*‖planeRep g z‖^2*
      ‖finiteSection S p (fun i => coeff i • groundRest ha c (v i)) z.1 z.2‖^2)=
      (∑ i ∈ S,‖coeff i‖^2*‖pairProj (Collision.generators Plane₂) g (p i)‖^2)-
        ‖pairProj (Collision.generators Plane₂) g
          (∑ i ∈ S,(coeff i*⟪unitPacket ha c,v i⟫_ℂ) • p i)‖^2 := by
  let k := fun i => coeff i*⟪unitPacket ha c,v i⟫_ℂ
  have hi (i : ι) : Integrable (fun z : ℝ × Plane =>
      ‖coeff i‖^2*(4*‖planeRep g z‖^2*‖planeRep (p i) z‖^2)) :=
    (free_planar_fourth g (p i)).1.const_mul _
  have hk := scalar_weighted_square ha c S g p k
  have he (z : ℝ × Plane) : 4*‖planeRep g z‖^2*
      ‖finiteSection S p (fun i => coeff i • groundRest ha c (v i)) z.1 z.2‖^2=
      (∑ i ∈ S,‖coeff i‖^2*(4*‖planeRep g z‖^2*‖planeRep (p i) z‖^2))-
        4*‖planeRep g z‖^2*‖finiteScalar S p k z.1 z.2‖^2 := by
    rw [section_ground_rest_norm ha c S p v hv coeff z,mul_sub,Finset.mul_sum]
    congr 1
    apply sum_congr rfl
    intro i hi
    ring
  simp_rw [he]
  rw [integral_sub (integrable_finsetSum S (fun i _ => hi i)) hk,
    integral_finsetSum S (fun i _ => hi i),finite_scalar_weighted]
  congr 1
  apply sum_congr rfl
  intro i hi'
  rw [integral_const_mul,(free_planar_fourth g (p i)).2]

end Strichartz.Free
