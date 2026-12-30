module

public import Strichartz.PlanarSectionForms
import all Strichartz.PlanarSectionForms

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The exact weighted planar Gram form of finite line-valued sections. -/
noncomputable section
open MeasureTheory Real Finset
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free
open Lens ProductL2
set_option maxHeartbeats 1000000

def weightedSectionForm {ι κ : Type} (S : Finset ι) (R : Finset κ)
    (g : PlaneH) (p : ι → PlaneH) (q : κ → PlaneH)
    (v : ι → LineH) (w : κ → LineH) (T : LineH →L[ℂ] LineH) (z : ℝ × Plane) : ℂ :=
  (4*‖planeRep g z‖^2:ℝ)*⟪finiteSection S p v z.1 z.2,T (finiteSection R q w z.1 z.2)⟫_ℂ

theorem weighted_section_expansion {ι κ : Type} (S : Finset ι) (R : Finset κ)
    (g : PlaneH) (p : ι → PlaneH) (q : κ → PlaneH)
    (v : ι → LineH) (w : κ → LineH) (T : LineH →L[ℂ] LineH) (z : ℝ × Plane) :
    weightedSectionForm S R g p q v w T z=
      ∑ i ∈ S, ∑ j ∈ R, freePlanarPair g (p i) (q j) z*⟪v i,T (w j)⟫_ℂ := by
  simp only [weightedSectionForm,finite_section_form,Finset.mul_sum]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  unfold freePlanarPair
  ring

theorem weighted_section_form {ι κ : Type} (S : Finset ι) (R : Finset κ)
    (g : PlaneH) (p : ι → PlaneH) (q : κ → PlaneH)
    (v : ι → LineH) (w : κ → LineH) (T : LineH →L[ℂ] LineH) :
    Integrable (weightedSectionForm S R g p q v w T) ∧
      (∫ z : ℝ × Plane, weightedSectionForm S R g p q v w T z)=
        ∑ i ∈ S, ∑ j ∈ R,
          ⟪pairProj (Collision.generators Plane₂) g (p i),
            pairProj (Collision.generators Plane₂) g (q j)⟫_ℂ*⟪v i,T (w j)⟫_ℂ := by
  have hi (i : ι) (j : κ) : Integrable (fun z => freePlanarPair g (p i) (q j) z*⟪v i,T (w j)⟫_ℂ) :=
    (free_planar_pairing g (p i) (q j)).1.mul_const _
  have hi' : Integrable (weightedSectionForm S R g p q v w T) := by
    change Integrable (fun z => weightedSectionForm S R g p q v w T z)
    simp_rw [weighted_section_expansion]
    exact integrable_finsetSum S fun i _ => integrable_finsetSum R fun j _ => hi i j
  refine ⟨hi',?_⟩
  simp_rw [weighted_section_expansion]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  apply sum_congr rfl
  intro i hi'
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  apply sum_congr rfl
  intro j hj
  erw [integral_mul_const,(free_planar_pairing g (p i) (q j)).2]

theorem weighted_section_square {ι : Type} (S : Finset ι) (g : PlaneH)
    (p : ι → PlaneH) (v : ι → LineH) :
    Integrable (fun z : ℝ × Plane => 4*‖planeRep g z‖^2*‖finiteSection S p v z.1 z.2‖^2) ∧
      (∫ z : ℝ × Plane, 4*‖planeRep g z‖^2*‖finiteSection S p v z.1 z.2‖^2)=
        (∑ i ∈ S, ∑ j ∈ S,
          ⟪pairProj (Collision.generators Plane₂) g (p i),
            pairProj (Collision.generators Plane₂) g (p j)⟫_ℂ*⟪v i,v j⟫_ℂ).re := by
  have h := weighted_section_form S S g p p v v (ContinuousLinearMap.id ℂ LineH)
  have hi := Complex.reCLM.integrable_comp h.1
  have he := Complex.reCLM.integral_comp_comm h.1
  rw [h.2] at he
  have hr (f : LineH) : (⟪f,f⟫_ℂ).re=‖f‖^2 := (norm_sq_eq_re_inner (𝕜:=ℂ) f).symm
  simp only [weightedSectionForm,ContinuousLinearMap.id_apply,
    Complex.reCLM_apply,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,hr] at hi he
  exact ⟨hi,he⟩

end Strichartz.Free
