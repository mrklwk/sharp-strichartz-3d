module

public import Strichartz.OscFactor
import all Strichartz.OscFactor
public import Strichartz.OscExpand
import all Strichartz.OscExpand
public import Strichartz.OscMatch
import all Strichartz.OscMatch
public import Strichartz.OscAverage
import all Strichartz.OscAverage

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Expansion of the weighted square with no change of summation order
between an infinite series and the spacetime integral. -/
noncomputable section
open MeasureTheory Real Finset
open scoped ComplexConjugate
namespace Strichartz.Free.Gauss.Signed.Coordinates
open Line.Fock.Basis OscTime Projection.Schur Lens

private theorem int_sum {ι : Type} (s : Finset ι) (F : ι → Lens.Space → ℂ) (G : ι → ℂ)
    (h : ∀ i ∈ s, Integrable (F i) ∧ (∫ z, F i z) = G i) :
    Integrable (fun z => ∑ i ∈ s, F i z) ∧
      (∫ z, ∑ i ∈ s, F i z) = ∑ i ∈ s, G i := by
  refine ⟨integrable_finsetSum _ (fun i hi => (h i hi).1),?_⟩
  rw [integral_finsetSum _ (fun i hi => (h i hi).1)]
  exact sum_congr rfl fun i hi => (h i hi).2

variable {a : ℂ} {p : PlaneH} {hp : Width a p} (w : Coordinates hp)
    {N : ℕ} {v : LineH} {G : H}

def mixedSpace (N : ℕ) (v : LineH) (G : H) (t : ℝ) (z : Lens.Space) : ℂ :=
  ∑ T ∈ blockBox N, ∑ i ∈ range (T.1+1),
    ∑ S ∈ blockBox N, ∑ j ∈ range (S.1+1),
      pref a (w.block v G) t T S i j * w.spacePair t T S i j z

theorem space_integrated (N : ℕ) (v : LineH) (G : H) (t : ℝ) :
    Integrable (w.mixedSpace N v G t) ∧
      (∫ z, w.mixedSpace N v G t z) = mixedTime a (w.block v G) N t := by
  unfold mixedSpace mixedTime
  refine int_sum _ _ _ fun T _ => ?_
  refine int_sum _ _ _ fun i hi => ?_
  refine int_sum _ _ _ fun S _ => ?_
  refine int_sum _ _ _ fun j hj => ?_
  refine ⟨(w.space_gram t T S i j).1.const_mul _,?_⟩
  erw [integral_const_mul]
  exact w.spatial_match v G t T S i j (mem_range_succ_iff.mp hi) (mem_range_succ_iff.mp hj)


private theorem expand_square (N : ℕ) (A : Hermites.Index → ℕ → ℂ) (z : ℂ)
    (hz : z ≠ 0) (r : ℝ) :
    (↑(r * ‖∑ T ∈ blockBox N, ∑ i ∈ range (T.1+1), A T i * z‖^2 / ‖z‖^2):ℂ) =
    ∑ T ∈ blockBox N, ∑ i ∈ range (T.1+1),
    ∑ S ∈ blockBox N, ∑ j ∈ range (S.1+1), (r:ℂ) * (conj (A T i) * A S j) := by
  simp only [← sum_mul,norm_mul,mul_pow,← mul_assoc,mul_div_cancel_right₀ _
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)),Complex.ofReal_mul,Complex.ofReal_pow,
    ← Complex.conj_mul',map_sum]
  simp only [mul_assoc]
  simp only [sum_mul]
  simp only [mul_sum]

theorem slice_expansion (hv : v ∈ lineSpan hp.2.1 N) (hG : G ∈ w.spaceSpan N) (t : ℝ) :
    (fun z : Lens.Space => (M w.radius (Free.U (separatedInput p v)) (Free.U G) (t,z):ℂ))
      =ᵐ[volume] w.mixedSpace N v G t := by
  have hz : traceFn hp.2.1 t 0 0 ≠ 0 := by
    intro h
    have hm := traceFn_sq hp.2.1 t
    rw [h,norm_zero,zero_pow (by decide : 2 ≠ 0)] at hm
    exact (div_pos (nu_pos hp.2.1 t) (sqrt_pos.mpr pi_pos)).ne hm
  filter_upwards [w.mixed_factor v G t,w.mixed_expansion hv hG t] with z hm he
  let A (T : Hermites.Index) (i : ℕ) :=
    amplitude a (w.block v G) t T i * planeFlow t (w.vector T i) (WithLp.toLp 2 z.1) *
      traceFn hp.2.1 t T.2.2.2 (√2*z.2)
  rw [hm,he]
  refine (expand_square N A _ hz _).trans ?_
  refine sum_congr rfl fun T _ => sum_congr rfl fun i _ => ?_
  refine sum_congr rfl fun S _ => sum_congr rfl fun j _ => ?_
  simp only [A,spacePair,planePair,tracePair,pref,map_mul,Complex.ofReal_mul]
  ring


theorem mixed_slice (hv : v ∈ lineSpan hp.2.1 N) (hG : G ∈ w.spaceSpan N) (t : ℝ) :
    Integrable (fun z : Lens.Space => M w.radius (Free.U (separatedInput p v)) (Free.U G) (t,z)) ∧
    (∫ z : Lens.Space, M w.radius (Free.U (separatedInput p v)) (Free.U G) (t,z)) =
      (mixedTime a (w.block v G) N t).re := by
  have he := w.slice_expansion hv hG t
  have hi := w.space_integrated N v G t
  have hr : (fun z : Lens.Space => M w.radius (Free.U (separatedInput p v)) (Free.U G) (t,z))
      =ᵐ[volume] fun z => (w.mixedSpace N v G t z).re := by
    filter_upwards [he] with z h
    exact (congrArg Complex.re h)
  refine ⟨hi.1.re.congr hr.symm,?_⟩
  rw [integral_congr_ae hr,← hi.2]
  exact integral_re hi.1

theorem mixed_identity (hv : v ∈ lineSpan hp.2.1 N) (hG : G ∈ w.spaceSpan N) :
    Integrable (M w.radius (Free.U (separatedInput p v)) (Free.U G)) ∧
      (∫ z, M w.radius (Free.U (separatedInput p v)) (Free.U G) z) = w.weightedSum N v G := by
  let F := M w.radius (Free.U (separatedInput p v)) (Free.U G)
  have hf : Measurable F := by
    have hm := w.radius_measurable
    have hu := measurable_U (separatedInput p v)
    have hg := measurable_U G
    unfold F M
    fun_prop
  have hn (z : Domain) : 0 ≤ F z := by
    have hp := w.radius_pos z
    unfold F M
    positivity
  have he (t : ℝ) : (∫ z : Lens.Space, F (t,z)) = (mixedTime a (w.block v G) N t).re :=
    (w.mixed_slice hv hG t).2
  have hm := mixed_average hp.2.1 (w.block v G) N
  have hi : Integrable F (volume.prod volume) := by
    refine (integrable_prod_iff hf.aestronglyMeasurable).mpr
      ⟨.of_forall (fun t => (w.mixed_slice hv hG t).1),?_⟩
    simp only [Real.norm_eq_abs,abs_of_nonneg (hn _),he]
    exact hm.1.re
  change Integrable F ∧ (∫ z, F z) = _
  rw [Measure.volume_eq_prod,integral_prod _ hi]
  simp_rw [he]
  exact ⟨hi,hm.2⟩

theorem integrals : w.Integrals := by
  intro N v G hv _ hG
  exact ⟨w.radius,w.radius_pos,(w.mixed_identity hv hG).1,w.square_integrable G,
    w.diagonal_identity hG,(w.mixed_identity hv hG).2⟩

end Strichartz.Free.Gauss.Signed.Coordinates

namespace Strichartz.Free.Gauss.Signed

theorem finite_oscillator : FiniteOscillator :=
  fun _ _ hp => (Coordinates.standard hp).integrals

end Strichartz.Free.Gauss.Signed
