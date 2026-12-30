module

public import Strichartz.SmoothTripleSum
import all Strichartz.SmoothTripleSum
public import Strichartz.SmoothAngleDefs
import all Strichartz.SmoothAngleDefs
public import Strichartz.SmoothSection
import all Strichartz.SmoothSection

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Integrated line tests under compact regularization

The line marginal is a pointwise upper bound. Integrate it against a
product of line densities, bound each resulting sixth moment by its
symmetric projection, and then sum with the original squared coefficients.
-/
noncomputable section
open MeasureTheory Real
namespace Strichartz.Free.Smooth
open Lens ProductL2

variable {κ : Type}

def lineW (n : ℕ) (v : κ → LineH) (i : κ) (z : ℝ × Lens.Space) :=
  ‖lineOsc (approx ℝ n (v i)) z.1 z.2.2‖^2

theorem lineW_measurable (n : ℕ) (v : κ → LineH) (i : κ) : Measurable (lineW n v i) :=
  ((lineOsc_measurable _).comp (measurable_fst.prodMk measurable_snd.snd)).norm.pow_const _

theorem lineW_nonneg (n : ℕ) (v : κ → LineH) (i : κ) (z : ℝ × Lens.Space) :
    0 ≤ lineW n v i z := sq_nonneg _

private def linePair (n : ℕ) (v : κ → LineH) (i j : κ) (z : ℝ × ℝ) : ℝ :=
  π * √3 * ‖lineOsc (approx ℝ n (v i)) z.1 z.2‖^2 * ‖lineOsc (approx ℝ n (v j)) z.1 z.2‖^2

variable [Countable κ] {n : ℕ} {v : κ → LineH} {a : κ → ℝ}
  {R : ℝ × Lens.Space → ℂ} (hv : Orthonormal ℂ v) (ha : HasSum (fun k => a k^2) 1)
  (hR : Measurable R)
  (hF : ∀ᵐ θ ∂angle, Integrable (fun p => ‖R (θ,p)‖^2)
    ((volume : Measure Plane).prod (volume : Measure ℝ)))
  (hL : ∀ᵐ θ ∂angle, ∀ᵐ y ∂(volume : Measure ℝ), (∫ x, ‖R (θ,x,y)‖^2) ≤
    ∑' k, a k^2 * ‖lineOsc (approx ℝ n (v k)) θ y‖^2)

include hv ha hR hF hL

private theorem line_moment (i j : κ) :
    Integrable (fun z => linePair n v i j (z.1,z.2.2) * ‖R z‖^2) oscMeasure ∧
    (∫ z, linePair n v i j (z.1,z.2.2) * ‖R z‖^2 ∂oscMeasure) ≤ tripleMass v a i j := by
  let P := fun z : ℝ × ℝ × Plane => R (z.1,z.2.2,z.2.1)
  have hP : Measurable P := hR.comp
    (measurable_fst.prodMk (measurable_snd.snd.prodMk measurable_snd.fst))
  have hψ : Measurable (linePair n v i j) :=
    (measurable_const.mul ((lineOsc_measurable _).norm.pow_const (2:ℕ))).mul
      ((lineOsc_measurable _).norm.pow_const (2:ℕ))
  have hf : ∀ᵐ θ ∂angle, Integrable (fun p => ‖P (θ,p)‖^2)
      ((volume : Measure ℝ).prod (volume : Measure Plane)) := by
    filter_upwards [hF] with θ hθ
    exact Measure.measurePreserving_swap.integrable_comp_of_integrable hθ
  have hm := Space.integrate_section_le (modes := fun k => lineOsc (approx ℝ n (v k)))
    (w := fun k => a k^2) (b := fun k => ‖threeProj Set.univ (v i) (v j) (v k)‖^2)
    hψ (fun z => by unfold linePair; positivity) hP hf (fun _ => sq_nonneg _) hL
    (fun k => (approx_sixth_le n (v i) (v j) (v k)).1)
    (fun k => (approx_sixth_le n (v i) (v j) (v k)).2) (tripleMass_sum hv ha i j)
  let e := MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
    (MeasurableEquiv.prodComm (α := Plane) (β := ℝ))
  have hp : MeasurePreserving e oscMeasure (angle.prod (volume.prod volume)) :=
    (MeasurePreserving.id angle).prod Measure.measurePreserving_swap
  exact ⟨hp.integrable_comp_of_integrable hm.1,(hp.integral_comp' _).trans_le hm.2⟩

theorem lineW_product (i j : κ) :
    Integrable (fun z => ‖R z‖^2 * (lineW n v i z * lineW n v j z)) oscMeasure ∧
    (∫ z, ‖R z‖^2 * (lineW n v i z * lineW n v j z) ∂oscMeasure) ≤
      tripleMass v a i j / (π*√3) := by
  have he : (fun z => ‖R z‖^2 * (lineW n v i z * lineW n v j z)) =
      fun z => (linePair n v i j (z.1,z.2.2) * ‖R z‖^2) / (π*√3) := by
    funext z
    apply (eq_div_iff (by positivity : π * √3 ≠ 0)).mpr
    unfold linePair lineW
    ring
  obtain ⟨hi,hm⟩ := line_moment hv ha hR hF hL i j
  rw [he,integral_div]
  exact ⟨hi.div_const _,div_le_div_of_nonneg_right hm (by positivity)⟩

theorem lineW_single (i : κ) :
    Integrable (fun z => ‖R z‖^2 * (lineW n v i z)^2) oscMeasure ∧
    (∫ z, ‖R z‖^2 * (lineW n v i z)^2 ∂oscMeasure) ≤ tripleMass v a i i / (π*√3) := by
  simpa only [sq] using lineW_product hv ha hR hF hL i i

theorem lineW_pair {i j : κ} (hij : i ≠ j) :
    Integrable (fun z => ‖R z‖^2 * (lineW n v i z + lineW n v j z)^2) oscMeasure ∧
    (∫ z, ‖R z‖^2 * (lineW n v i z + lineW n v j z)^2 ∂oscMeasure) ≤
      (1+a i^2+a j^2) / (π*√3) := by
  obtain ⟨hi,ei⟩ := lineW_single hv ha hR hF hL i
  obtain ⟨hb,eb⟩ := lineW_product hv ha hR hF hL i j
  obtain ⟨hj,ej⟩ := lineW_single hv ha hR hF hL j
  have he : (fun z => ‖R z‖^2 * (lineW n v i z + lineW n v j z)^2) =
      fun z => ‖R z‖^2 * (lineW n v i z)^2 +
        2 * (‖R z‖^2 * (lineW n v i z * lineW n v j z)) +
        ‖R z‖^2 * (lineW n v j z)^2 := by
    funext z
    ring
  rw [he]
  refine ⟨(hi.add (hb.const_mul 2)).add hj,?_⟩
  have hsum := integral_add (hi.add (hb.const_mul 2)) hj
  simp only [Pi.add_apply] at hsum
  rw [hsum,integral_add hi (hb.const_mul 2),integral_const_mul]
  refine le_trans ?_ (div_le_div_of_nonneg_right (tripleMass_two hv ha hij) (by positivity))
  rw [add_div,add_div,mul_div_assoc]
  exact add_le_add (add_le_add ei (mul_le_mul_of_nonneg_left eb (by norm_num))) ej

end Strichartz.Free.Smooth
