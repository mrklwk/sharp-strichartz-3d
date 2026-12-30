module

public import Strichartz.SmoothSection
import all Strichartz.SmoothSection
public import Strichartz.SmoothPlaneEquiv
import all Strichartz.SmoothPlaneEquiv
public import Strichartz.FactorFlowIsometry
import all Strichartz.FactorFlowIsometry
public import Strichartz.SchmidtFree
import all Strichartz.SchmidtFree

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Marginal bounds on the full oscillator evolution of the compact approximation

We keep the original Schmidt coefficients, including in the summability
bound. The approximating operator factors before taking the angles.
-/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace Topology
namespace Strichartz.Free.Smooth
open Lens ProductL2
variable {F : H} {ι : Type} (d : Decomposition F ι)

theorem spatial_finite (g : H) :
    ∀ᵐ θ ∂angle, Integrable (fun p => ‖compactify U g (θ,p)‖^2)
      ((volume : Measure Plane).prod (volume : Measure ℝ)) := by
  filter_upwards [compactify_isometry] with θ hθ
  obtain ⟨T,hT⟩ := hθ
  have hm := Lp.memLp (T g)
  refine ((memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm).congr ?_
  filter_upwards [hT g] with x hx
  exact congrArg (fun z : ℂ => ‖z‖^2) hx

theorem compact_osc_series (n : ℕ) {θ : ℝ}
    (P : PlaneH →ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure Plane))
    (Q : LineH →ₗᵢ[ℂ] LineH)
    (T : H →ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure Lens.Space))
    (hP : ∀ g, ⇑(P g) =ᵐ[volume] planeOsc g θ)
    (hQ : ∀ v, ⇑(Q v) =ᵐ[volume] lineOsc v θ)
    (hT : ∀ f, ⇑(T f) =ᵐ[volume] fun x => compactify U f (θ,x))
    (hf : ∀ i : Unit ⊕ ι, ∀ᵐ x ∂(volume : Measure Lens.Space),
      compactify U (separatedInput (approx Plane₂ n (d.g i)) (approx ℝ n (d.v i))) (θ,x) =
        planeOsc (approx Plane₂ n (d.g i)) θ x.1 * lineOsc (approx ℝ n (d.v i)) θ x.2) :
    HasSum (fun i => (d.a i:ℂ) • tensor (P (approx Plane₂ n (d.g i))) (Q (approx ℝ n (d.v i))))
      (T (approx R3 n F)) := by
  have hs := d.series.map (approx R3 n) (approx R3 n).continuous
  refine (hs.map T T.continuous).congr_fun ?_
  intro i
  rw [Function.comp_apply,Function.comp_apply,map_smul,map_smul,approx_factor]
  congr 1
  apply Lp.ext
  let p := approx Plane₂ n (d.g i)
  let q := approx ℝ n (d.v i)
  change ∀ᵐ x ∂((volume : Measure Plane).prod (volume : Measure ℝ)),
    tensor (P p) (Q q) x = T (separatedInput p q) x
  filter_upwards [tensor_ae (P p) (Q q),
    Measure.quasiMeasurePreserving_fst.ae (hP p),
    Measure.quasiMeasurePreserving_snd.ae (hQ q),
    hT (separatedInput p q),hf i] with x h₁ h₂ h₃ h₄ h₅
  rw [h₁,h₂,h₃,h₄]
  exact h₅.symm

theorem compact_osc_ae [Countable ι] (n : ℕ) :
    ∀ᵐ θ ∂angle, ∀ i : Unit ⊕ ι, ∀ᵐ x ∂(volume : Measure Lens.Space),
      compactify U (separatedInput (approx Plane₂ n (d.g i)) (approx ℝ n (d.v i))) (θ,x) =
        planeOsc (approx Plane₂ n (d.g i)) θ x.1 * lineOsc (approx ℝ n (d.v i)) θ x.2 :=
  ae_all_iff.mpr (fun _ => compactify_factor_slice _ _)

variable [Countable ι]

theorem plane_marginal (n : ℕ) :
    ∀ᵐ θ ∂angle, ∀ᵐ x ∂(volume : Measure Plane),
      (∫ y, ‖compactify U (approx R3 n F) (θ,x,y)‖^2) ≤
        ∑' i, d.a i^2 * ‖planeOsc (approx Plane₂ n (d.g i)) θ x‖^2 := by
  filter_upwards [planeOsc_isometry,lineOsc_isometry,compactify_isometry,compact_osc_ae d n]
    with θ h₁ h₂ h₃ hf
  obtain ⟨P,hP⟩ := h₁
  obtain ⟨Q,hQ⟩ := h₂
  obtain ⟨T,hT⟩ := h₃
  have hs : Summable fun i => d.a i^2 * ‖P (approx Plane₂ n (d.g i))‖^2 := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_ d.mass.summable
    intro i
    rw [P.norm_map]
    apply mul_le_of_le_one_right (sq_nonneg _)
    have hb := (approx_le n (d.g i)).trans_eq (d.plane.norm_eq_one i)
    simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) hb 2
  let B := Q.toContinuousLinearMap.comp (approx ℝ n)
  have hB (v : LineH) : ‖B v‖ ≤ ‖v‖ := (Q.norm_map _).le.trans (approx_le n v)
  exact section_contraction_rep_other (μ := volume) (ν := volume)
    (a := d.a) (u := fun i => P (approx Plane₂ n (d.g i)))
    (R := T (approx R3 n F)) (r := fun x => compactify U (approx R3 n F) (θ,x))
    (e := fun i => planeOsc (approx Plane₂ n (d.g i)) θ)
    d.line hB hs (compact_osc_series d n P Q T hP hQ hT hf)
    (hT (approx R3 n F)) (fun i => hP _)

theorem line_marginal (n : ℕ) :
    ∀ᵐ θ ∂angle, ∀ᵐ y ∂(volume : Measure ℝ),
      (∫ x, ‖compactify U (approx R3 n F) (θ,x,y)‖^2) ≤
        ∑' i, d.a i^2 * ‖lineOsc (approx ℝ n (d.v i)) θ y‖^2 := by
  filter_upwards [planeOsc_isometry,lineOsc_isometry,compactify_isometry,compact_osc_ae d n]
    with θ h₁ h₂ h₃ hf
  obtain ⟨P,hP⟩ := h₁
  obtain ⟨Q,hQ⟩ := h₂
  obtain ⟨T,hT⟩ := h₃
  have hs : Summable fun i => d.a i^2 * ‖Q (approx ℝ n (d.v i))‖^2 := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_ d.mass.summable
    intro i
    rw [Q.norm_map]
    apply mul_le_of_le_one_right (sq_nonneg _)
    have hb := (approx_le n (d.v i)).trans_eq (d.line.norm_eq_one i)
    simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) hb 2
  let A := P.toContinuousLinearMap.comp (approx Plane₂ n)
  have hA (g : PlaneH) : ‖A g‖ ≤ ‖g‖ := (P.norm_map _).le.trans (approx_le n g)
  exact section_contraction_rep (μ := volume) (ν := volume)
    (a := d.a) (v := fun i => Q (approx ℝ n (d.v i)))
    (R := T (approx R3 n F)) (r := fun x => compactify U (approx R3 n F) (θ,x))
    (w := fun i => lineOsc (approx ℝ n (d.v i)) θ)
    d.plane hA hs (compact_osc_series d n P Q T hP hQ hT hf)
    (hT (approx R3 n F)) (fun i => hQ _)

end Strichartz.Free.Smooth
