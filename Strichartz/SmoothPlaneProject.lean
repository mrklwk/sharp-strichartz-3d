module

public import Strichartz.SmoothPlaneCut
import all Strichartz.SmoothPlaneCut
public import Strichartz.UniqueFamily
import all Strichartz.UniqueFamily
public import Strichartz.PairProjection
import all Strichartz.PairProjection

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Multiplication by any bounded real function of the collision data
commutes with the collision projection. Gaussian masks on both factors
are an example since their product only depends on the total energy.
-/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace
namespace Strichartz.Free.Smooth
open Collision ProductL2

theorem Weight.commutes {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {J : X → Y} {S : Set (Lp ℂ 2 μ)}
    (w : Weight X) (hJ : Measurable J) (hs : Family μ J S)
    {W : Y → ℝ} (hW : Measurable W) (he : ∀ x, w.val x = W (J x))
    (v : Lp ℂ 2 μ) : proj S (w.act μ v) = w.act μ (proj S v) := by
  have hmap : MeasurePreserving J μ (μ.map J) := ⟨hJ,rfl⟩
  have stable (u : Lp ℂ 2 μ) : w.act μ (proj S u) ∈ Collision.sub S := by
    obtain ⟨g,hg⟩ := hs.representation hmap u
    refine hs.total (F := fun y => (W y : ℂ) * g y)
      (hW.complex_ofReal.mul (Lp.stronglyMeasurable g).measurable) ?_
    filter_upwards [w.act_ae (proj S u),hg] with x hx hy
    rw [hx,he,hy]
  refine Submodule.eq_starProjection_of_mem_orthogonal (stable v) ?_
  rw [Submodule.mem_orthogonal]
  intro u hu
  have hp : proj S u = u := Submodule.starProjection_eq_self_iff.mpr hu
  have hs' := stable u
  rw [hp] at hs'
  rw [inner_sub_right,← w.act_inner,← w.act_inner,← inner_sub_right]
  exact (Submodule.mem_orthogonal _ _).mp
    ((Collision.sub S).sub_starProjection_mem_orthogonal v) _ hs'

def pairWeight (n : ℕ) : Weight (Plane₂ × Plane₂) where
  val p := mask n p.1 * mask n p.2
  meas := ((continuous_mask n).comp continuous_fst).measurable.mul
    ((continuous_mask n).comp continuous_snd).measurable
  bound p := by
    rw [abs_of_pos (mul_pos (mask_pos _ _) (mask_pos _ _))]
    exact mul_le_one₀ (mask_le _ _) (mask_pos _ _).le (mask_le _ _)

def pairCut (n : ℕ) : PairH →L[ℂ] PairH := (pairWeight n).act _

theorem pairCut_commutes (n : ℕ) (u : PairH) :
    proj (gaussianPair Plane₂) (pairCut n u) =
      pairCut n (proj (gaussianPair Plane₂) u) := by
  let W := fun z : Spacetime Plane₂ => exp (z.snd / (2*π) / ((n:ℝ)+1))
  refine (pairWeight n).commutes continuous_pairMomentum.measurable (gaussianPair_family Plane₂)
    (W := W) (by unfold W; fun_prop) ?_ u
  intro p
  change mask n p.1 * mask n p.2 =
    exp ((-2*π*‖p.1‖^2 + -2*π*‖p.2‖^2) / (2*π) / ((n:ℝ)+1))
  rw [mask,mask,← exp_add]
  congr 1
  field_simp

theorem pairCut_tensor (n : ℕ) (p q : PlaneH) :
    pairCut n (tensor p q) = tensor (cut Plane₂ n p) (cut Plane₂ n q) := by
  apply Lp.ext
  filter_upwards [(pairWeight n).act_ae (tensor p q),tensor_ae p q,
      tensor_ae (cut Plane₂ n p) (cut Plane₂ n q),
      Measure.quasiMeasurePreserving_fst.ae (cut_ae n p),
      Measure.quasiMeasurePreserving_snd.ae (cut_ae n q)] with x hx ht he h₁ h₂
  rw [pairCut,hx,ht,he,h₁,h₂]
  dsimp only [pairWeight]
  rw [Complex.ofReal_mul]
  ring

theorem pair_cut_le (n : ℕ) (p q : PlaneH) :
    ‖pairProj (gaussianSet Plane₂) (cut Plane₂ n p) (cut Plane₂ n q)‖ ≤
      ‖pairProj (gaussianSet Plane₂) p q‖ := by
  change ‖proj (gaussianPair Plane₂) (tensor (cut Plane₂ n p) (cut Plane₂ n q))‖ ≤
    ‖proj (gaussianPair Plane₂) (tensor p q)‖
  rw [← pairCut_tensor,pairCut_commutes]
  exact (pairWeight n).act_le _

end Strichartz.Free.Smooth
