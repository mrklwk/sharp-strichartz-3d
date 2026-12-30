module

public import Strichartz.MultiplierNormalization
import all Strichartz.MultiplierNormalization
public import Strichartz.BasisFatou
import all Strichartz.BasisFatou

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The assembled finite multiplier acts on the actual three-dimensional
free solution. -/
noncomputable section
open MeasureTheory Real Polynomial Finset
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free
open Lens Gauss.Line.Fock Gauss.Line.Fock.Basis Gauss.OscTime Strichartz.Schmidt.Replace
set_option maxHeartbeats 1500000

def finiteInput {ι : Type} (S : Finset ι) (p : ι → PlaneH) (v : ι → LineH) : H :=
  ∑ i ∈ S,separatedInput (p i) (v i)

theorem finite_input_free {ι : Type} (S : Finset ι) (p : ι → PlaneH) (v : ι → LineH) :
    U (finiteInput S p v)=ᵐ[volume] fun z : ℝ × Lens.Space =>
      ∑ i ∈ S,planeRep (p i) (z.1,z.2.1)*lineRep (v i) (z.1,z.2.2) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have h := Variational.U_mul (0:ℂ) (0:H)
    simpa only [finiteInput,Finset.sum_empty,zero_smul,zero_mul] using h
  | @insert i S hi ih =>
    have h := linear_U 1 1 (separatedInput (p i) (v i)) (finiteInput S p v)
    simp only [one_smul] at h
    simp only [finiteInput,Finset.sum_insert hi] at *
    filter_upwards [h,ih,Decomposition.free_rank (p i) (v i)] with z hz hs hr
    rw [hz,hr,hs]

theorem finite_section_free {ι : Type} (S : Finset ι) (p : ι → PlaneH)
    (v : ι → LineH) (t : ℝ) (x : Plane) :
    ⇑(lineFlow t (finiteSection S p v t x))=ᵐ[volume]
      fun y : ℝ => ∑ i ∈ S,planeRep (p i) (t,x)*lineRep (v i) (t,y) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [finiteSection,Finset.sum_empty]
    change ⇑(DimFlow.evolve t (0:LineH))=ᵐ[volume] fun _ => 0
    rw [map_zero]
    exact Lp.coeFn_zero ℂ 2 (volume:Measure ℝ)
  | @insert i S hi ih =>
    have he : lineFlow t (finiteSection (insert i S) p v t x)=
        planeRep (p i) (t,x) • lineFlow t (v i)+lineFlow t (finiteSection S p v t x) := by
      change DimFlow.evolve t (finiteSection (insert i S) p v t x)=_
      simp only [finiteSection,Finset.sum_insert hi,map_add,map_smul]
      rfl
    rw [he]
    filter_upwards [Lp.coeFn_add (planeRep (p i) (t,x) • lineFlow t (v i))
        (lineFlow t (finiteSection S p v t x)),
      Lp.coeFn_smul (planeRep (p i) (t,x)) (lineFlow t (v i)),
      Filter.EventuallyEq.symm (lineRep_slice (v i) t),ih] with y hadd hsm hv hs
    simp only [hadd,Pi.add_apply,hsm,Pi.smul_apply,smul_eq_mul,hv,hs,Finset.sum_insert hi]

theorem finite_input_section {ι : Type} (S : Finset ι) (p : ι → PlaneH) (v : ι → LineH) :
    ∀ᵐ t : ℝ ∂volume, ∀ᵐ x : Plane ∂volume, ∀ᵐ y : ℝ ∂volume,
      U (finiteInput S p v) (t,x,y)=lineFlow t (finiteSection S p v t x) y := by
  have h := Measure.ae_ae_of_ae_prod (finite_input_free S p v)
  filter_upwards [h] with t ht
  filter_upwards [Measure.ae_ae_of_ae_prod ht] with x hx
  filter_upwards [hx,finite_section_free S p v t x] with y hy hs
  exact hy.trans hs.symm

variable {a : ℂ} (ha : 0 < a.re) (c : ℂ)

theorem finite_multiplier_cost {ι : Type} (S : Finset ι) (g : PlaneH)
    (p : ι → PlaneH) (hp : Orthonormal ℂ p) (b : ι → ℂ) (w : ι → LineH)
    (hw : ∀ i ∈ S,⟪unitPacket ha c,w i⟫_ℂ=0) :
    Gauss.Signed.cost (separatedInput g (unitPacket ha c))
      (finiteInput S p (fun i => b i • unitPacket ha c+w i)) ≤ constant*(
      A*(∫ z : ℝ × Plane,4*‖planeRep g z‖^2*‖finiteScalar S p b z.1 z.2‖^2)+
      B*(∑ i ∈ S,‖b i‖^2)+
      E*(∫ z : ℝ × Plane,4*‖planeRep g z‖^2*‖finiteSection S p w z.1 z.2‖^2)+
      ∑ i ∈ S,∫ t : ℝ,multiplierEnergy ha c (w i) t) := by
  let G := unitPacket ha c
  let f := finiteInput S p (fun i => b i • G+w i)
  let L := fun z : ℝ × Plane => ∫ y : ℝ,
    ‖planeRep g z*lineFlow z.1 G y‖^(4/3:ℝ)*
      ‖lineFlow z.1 (finiteSection S p (fun i => b i • G+w i) z.1 z.2) y‖^2
  obtain ⟨hi,hb⟩ := finite_multiplier_physical ha c S g p hp b w hw
  change Integrable L at hi
  have hcost := Gauss.Signed.cost_integrable (separatedInput g G) f
  have he : Gauss.Signed.cost (separatedInput g G) f=∫ z : ℝ × Plane,L z := by
    unfold Gauss.Signed.cost
    change (∫ z : ℝ × Lens.Space, ‖U (separatedInput g G) z‖^(4/3:ℝ)*‖U f z‖^2
      ∂volume.prod volume)=(∫ z : ℝ × Plane,L z ∂volume.prod volume)
    rw [integral_prod _ hcost,integral_prod _ hi]
    have hf := finite_input_section S p (fun i => b i • G+w i)
    have hg := Measure.ae_ae_of_ae_prod (Decomposition.free_rank g G)
    apply integral_congr_ae
    filter_upwards [hf,hg,hcost.prod_right_ae] with t hft hgt hint
    rw [Measure.volume_eq_prod,integral_prod _ hint]
    apply integral_congr_ae
    filter_upwards [hft,Measure.ae_ae_of_ae_prod hgt] with x hx hgx
    apply integral_congr_ae
    filter_upwards [hx,hgx,Filter.EventuallyEq.symm (lineRep_slice G t)] with y hy hgy hG
    rw [hy,hgy,hG]
  rw [he]
  exact hb

end Strichartz.Free
