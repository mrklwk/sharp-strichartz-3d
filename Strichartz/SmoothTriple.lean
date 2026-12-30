module

public import Strichartz.SmoothPlaneCut
import all Strichartz.SmoothPlaneCut
public import Strichartz.MomentumIdentities
import all Strichartz.MomentumIdentities

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # The triple moment under compact regularization

It suffices to dominate each smoothed triple by projection of the
original tensor onto the closed span of all equal-factor cubes.
This avoids having to identify the Fourier image of each Gaussian.
-/
noncomputable section
open MeasureTheory Submodule
open scoped InnerProductSpace
namespace Strichartz.Free.Smooth
open Collision ProductL2 Lens

def tripleWeight (n : ℕ) : Weight (ℝ × ℝ × ℝ) where
  val z := mask n z.1 * (mask n z.2.1 * mask n z.2.2)
  meas := ((continuous_mask n).comp continuous_fst).measurable.mul
    (((continuous_mask n).comp continuous_snd.fst).measurable.mul
      ((continuous_mask n).comp continuous_snd.snd).measurable)
  bound z := by
    rw [abs_of_pos (mul_pos (mask_pos _ _) (mul_pos (mask_pos _ _) (mask_pos _ _)))]
    exact mul_le_one₀ (mask_le _ _) (mul_pos (mask_pos _ _) (mask_pos _ _)).le
      (mul_le_one₀ (mask_le _ _) (mask_pos _ _).le (mask_le _ _))

def tripleCut (n : ℕ) : TripleH →L[ℂ] TripleH := (tripleWeight n).act _

private theorem three_ae (p q v : LineH) :
    ∀ᵐ z ∂(volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ)),
      three p q v z = p z.1 * (q z.2.1 * v z.2.2) := by
  filter_upwards [tensor_ae p (tensor q v),
    Measure.quasiMeasurePreserving_snd.ae (tensor_ae q v)] with z h a
  rw [three,h,a]

theorem tripleCut_tensor (n : ℕ) (p q v : LineH) :
    tripleCut n (three p q v) = three (cut ℝ n p) (cut ℝ n q) (cut ℝ n v) := by
  apply Lp.ext
  filter_upwards [(tripleWeight n).act_ae (three p q v),three_ae p q v,
    three_ae (cut ℝ n p) (cut ℝ n q) (cut ℝ n v),
    Measure.quasiMeasurePreserving_fst.ae (cut_ae n p),
    Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_fst.ae (cut_ae n q)),
    Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae (cut_ae n v))]
    with z hw he he' hp hq hv
  rw [tripleCut,hw,he,he',hp,hq,hv]
  dsimp only [tripleWeight]
  simp only [Complex.ofReal_mul]
  ring

private def cubes (S : Set LineH) : Set TripleH := (fun v => three v v v) '' S

/-- Any smoothed projection against cubes can be evaluated after
projecting the unsmoothed input onto the closed span of all cubes. -/
theorem tripleCut_project (n : ℕ) (S : Set LineH) (u : TripleH) :
    projectOn ((fun v => three v v v) '' S) (tripleCut n u) =
    projectOn ((fun v => three v v v) '' S) (tripleCut n
      (projectOn ((fun v => three v v v) '' Set.univ) u)) := by
  let x := u - projectOn (cubes Set.univ) u
  have hx : x ∈ (span ℂ (cubes Set.univ)).topologicalClosureᗮ :=
    (span ℂ (cubes Set.univ)).topologicalClosure.sub_starProjection_mem_orthogonal u
  rw [← sub_eq_zero,← map_sub,← map_sub]
  change projectOn (cubes S) (tripleCut n x) = 0
  unfold projectOn
  rw [starProjection_apply,← Submodule.coe_zero (p := (span ℂ (cubes S)).topologicalClosure),
    Subtype.coe_inj,orthogonalProjectionOnto_eq_zero_iff,orthogonal_closure,mem_orthogonal]
  have hs : span ℂ (cubes S) ≤ (ℂ ∙ (tripleCut n x))ᗮ := by
    refine span_le.mpr ?_
    rintro _ ⟨v,hv,rfl⟩
    rw [SetLike.mem_coe,mem_orthogonal_singleton_iff_inner_left]
    rw [tripleCut,← (tripleWeight n).act_inner]
    have hmem : tripleCut n (three v v v) ∈ (span ℂ (cubes Set.univ)).topologicalClosure := by
      rw [tripleCut_tensor]
      exact (span ℂ _).le_topologicalClosure (subset_span ⟨cut ℝ n v, Set.mem_univ _, rfl⟩)
    exact (mem_orthogonal _ _).mp hx _ hmem
  exact fun _ hz => mem_orthogonal_singleton_iff_inner_left.mp (hs hz)

theorem triple_cut_le (n : ℕ) (S : Set LineH) (p q v : LineH) :
    ‖threeProj S (cut ℝ n p) (cut ℝ n q) (cut ℝ n v)‖ ≤
      ‖threeProj Set.univ p q v‖ := by
  unfold threeProj
  rw [← tripleCut_tensor,tripleCut_project]
  exact (Submodule.norm_starProjection_apply_le _ _).trans ((tripleWeight n).act_le _)

theorem triple_fourier_eq (p q v : LineH) :
    ‖threeProj Set.univ p q v‖ =
      ‖threeProj Set.univ (DimFlow.fourier ℝ p) (DimFlow.fourier ℝ q)
        (DimFlow.fourier ℝ v)‖ := by
  have h := unitary_triple (DimFlow.fourier ℝ) Set.univ p q v p q v
  have hs : DimFlow.fourier ℝ '' Set.univ = Set.univ :=
    Set.image_univ.trans (Set.range_eq_univ.mpr (DimFlow.fourier ℝ).surjective)
  rw [hs] at h
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [@InnerProductSpace.norm_sq_eq_re_inner ℂ _ _ _ _ _,
      @InnerProductSpace.norm_sq_eq_re_inner ℂ _ _ _ _ _]
  exact congrArg Complex.re h

theorem approx_triple_le (n : ℕ) (p q v : LineH) :
    ‖threeProj (generators ℝ) (approx ℝ n p) (approx ℝ n q) (approx ℝ n v)‖ ≤
      ‖threeProj Set.univ p q v‖ := by
  have h (a b c : LineH) :
      ‖threeProj (generators ℝ) a b c‖ =
      ‖threeProj (gaussianSet ℝ) (DimFlow.fourier ℝ a) (DimFlow.fourier ℝ b)
        (DimFlow.fourier ℝ c)‖ := by
    have hu := unitary_triple (DimFlow.fourier ℝ) (generators ℝ) a b c a b c
    rw [generators_image] at hu
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [@InnerProductSpace.norm_sq_eq_re_inner ℂ _ _ _ _ _,
        @InnerProductSpace.norm_sq_eq_re_inner ℂ _ _ _ _ _]
    exact congrArg Complex.re hu
  rw [h,approx_apply,approx_apply,approx_apply,LinearIsometryEquiv.apply_symm_apply,
    LinearIsometryEquiv.apply_symm_apply,LinearIsometryEquiv.apply_symm_apply]
  refine (triple_cut_le n _ _ _ _).trans ?_
  rw [← triple_fourier_eq]
  exact triple_cut_le n _ p q v

theorem approx_sixth_le (n : ℕ) (p q v : LineH) :
    Integrable (sixthField (approx ℝ n p) (approx ℝ n q) (approx ℝ n v))
      (angle.prod volume) ∧
    (∫ z, sixthField (approx ℝ n p) (approx ℝ n q) (approx ℝ n v) z ∂angle.prod volume) ≤
      ‖threeProj Set.univ p q v‖^2 := by
  obtain ⟨hi,he⟩ := line_projection (approx ℝ n p) (approx ℝ n q) (approx ℝ n v)
  exact ⟨hi,he.trans_le (pow_le_pow_left₀ (norm_nonneg _) (approx_triple_le n p q v) 2)⟩

end Strichartz.Free.Smooth
