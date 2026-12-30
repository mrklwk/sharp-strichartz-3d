module

public import Strichartz.ExchangeLaw
import all Strichartz.ExchangeLaw
public import Strichartz.DensePlaneField
import all Strichartz.DensePlaneField
public import Strichartz.DenseFactors
import all Strichartz.DenseFactors
public import Strichartz.DenseMoment
import all Strichartz.DenseMoment

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Extension of the planar and line projection formulas

Each factor can be approximated independently. Polarization supplies
all the cross terms for the selected subsequences. Thus their product
converges in L² as well as pointwise almost everywhere.
-/
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace
namespace Strichartz.Free
open Lens

theorem dense_plane_approx {D : Set PlaneH} (hd : Dense D) (p : PlaneH) :
    ∃ f : ℕ → PlaneH, (∀ n, f n ∈ D) ∧ Tendsto f atTop (𝓝 p) ∧
      ∀ᵐ z ∂angle.prod (volume : Measure Plane),
        Tendsto (fun n => planeOsc (f n) z.1 z.2) atTop (𝓝 (planeOsc p z.1 z.2)) := by
  obtain ⟨g,hg,ht⟩ := mem_closure_iff_seq_limit.mp (hd p)
  obtain ⟨φ,hφ,h⟩ := planeOsc_subseq ht
  exact ⟨g ∘ φ,fun n => hg (φ n),ht.comp hφ.tendsto_atTop,h⟩

theorem dense_line_approx {D : Set LineH} (hd : Dense D) (p : LineH) :
    ∃ f : ℕ → LineH, (∀ n, f n ∈ D) ∧ Tendsto f atTop (𝓝 p) ∧
      ∀ᵐ z ∂angle.prod (volume : Measure ℝ),
        Tendsto (fun n => lineOsc (f n) z.1 z.2) atTop (𝓝 (lineOsc p z.1 z.2)) := by
  obtain ⟨g,hg,ht⟩ := mem_closure_iff_seq_limit.mp (hd p)
  obtain ⟨φ,hφ,h⟩ := lineOsc_subseq ht
  exact ⟨g ∘ φ,fun n => hg (φ n),ht.comp hφ.tendsto_atTop,h⟩

private theorem polarized_moment_limit {Ω E J : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [TopologicalSpace E] [NormedAddCommGroup J] [InnerProductSpace ℂ J]
    (B : E → Ω → ℂ) (M : E → J) (H : Ω → ℝ)
    (hm : ∀ e, Measurable (B e)) (hc : Continuous M)
    {e : E} (he : H = fun z => ‖B e z‖^2)
    {s : ℕ → E} (hs : Tendsto s atTop (𝓝 e))
    (ha : ∀ᵐ z ∂μ, Tendsto (fun n => B (s n) z) atTop (𝓝 (B e z)))
    (hp : ∀ n m, Integrable (fun z => star (B (s n) z) * B (s m) z) μ ∧
      (∫ z, star (B (s n) z) * B (s m) z ∂μ) = ⟪M (s n),M (s m)⟫_ℂ) :
    Integrable H μ ∧ (∫ z, H z ∂μ) = ‖M e‖^2 := by
  rw [he]
  exact DenseMoment.of_inner (B := B ∘ s) ((hc.tendsto e).comp hs)
    (fun n => hm (s n)) ha (fun n m => (hp n m).1) (fun n m => (hp n m).2)

theorem PlaneProjection.of_dense {D P : Set PlaneH} (hd : Dense D)
    (he : PolarizedPlane D P) : PlaneProjection P := by
  intro p q
  obtain ⟨f,hf,tf,af⟩ := dense_plane_approx hd p
  obtain ⟨g,hg,tg,ag⟩ := dense_plane_approx hd q
  refine polarized_moment_limit (μ := angle.prod volume)
    (fun i : PlaneH × PlaneH => pairOsc i.1 i.2) (fun i => pairProj P i.1 i.2)
    (fourthField p q) (fun _ => measurable_pairOsc _ _) (continuous_pairProj P)
    (e := (p,q)) (pairOsc_sq p q).symm (tf.prodMk_nhds tg) ?_
    (fun n m => he _ (hf n) _ (hg n) _ (hf m) _ (hg m))
  filter_upwards [af,ag] with z h₁ h₂
  exact (tendsto_const_nhds.mul h₁).mul h₂

theorem LineProjection.of_dense {D S : Set LineH} (hd : Dense D)
    (he : PolarizedLine D S) : LineProjection S := by
  intro p q r
  obtain ⟨f,hf,tf,af⟩ := dense_line_approx hd p
  obtain ⟨g,hg,tg,ag⟩ := dense_line_approx hd q
  obtain ⟨k,hk,tk,ak⟩ := dense_line_approx hd r
  refine polarized_moment_limit (μ := angle.prod volume)
    (fun i : LineH × LineH × LineH => tripleOsc i.1 i.2.1 i.2.2)
    (fun i => threeProj S i.1 i.2.1 i.2.2)
    (sixthField p q r) (fun _ => measurable_tripleOsc _ _ _) (continuous_threeProj S)
    (e := (p,q,r)) (tripleOsc_sq p q r).symm (tf.prodMk_nhds (tg.prodMk_nhds tk)) ?_
    (fun n m => he _ (hf n) _ (hg n) _ (hk n) _ (hf m) _ (hg m) _ (hk m))
  filter_upwards [af,ag,ak] with z h₁ h₂ h₃
  exact ((tendsto_const_nhds.mul h₁).mul h₂).mul h₃

/-- The only three identities about lower-dimensional evolutions used below.
They are independent of attainment and of the sharp 3D comparison. -/
def ProjectionIdentities : Prop :=
  ∃ (P : Set PlaneH) (S : Set LineH) (A : ℝ → Rotation),
    PlaneProjection P ∧ LineProjection S ∧ ExchangeLaw A P

theorem projectionIdentities_of_polarized {D P : Set PlaneH} {E S : Set LineH} {A : ℝ → Rotation}
    (hd : Dense D) (he : Dense E) (hp : PolarizedPlane D P) (hl : PolarizedLine E S)
    (hx : ExchangeLaw A P) : ProjectionIdentities :=
  ⟨P,S,A,PlaneProjection.of_dense hd hp,LineProjection.of_dense he hl,hx⟩

end Strichartz.Free
