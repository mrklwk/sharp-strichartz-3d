module

public import Strichartz.LineFockGround
import all Strichartz.LineFockGround
public import Strichartz.SmoothPlane
import all Strichartz.SmoothPlane
public import Strichartz.SwapCircleProduct
import all Strichartz.SwapCircleProduct

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Reflection that exchanges the two relative coordinates of an input
pair and leaves their total momentum and energy unchanged. -/
noncomputable section
open MeasureTheory Real Filter
open scoped InnerProductSpace ComplexConjugate Topology
namespace Strichartz.Free.Gauss.Line.Fock
open ProductL2

abbrev Quad := (ℝ × ℝ) × (ℝ × ℝ)
abbrev QuadH := Lp ℂ 2 (pairs.prod pairs)
abbrev planes := (volume : Measure Plane₂).prod (volume : Measure Plane₂)

def orient (p : Quad) : Plane₂ × Plane₂ :=
  (WithLp.toLp 2 ((frame p.1).1,(frame p.2).1),
    WithLp.toLp 2 ((frame p.1).2,(frame p.2).2))

theorem orient_mp : MeasurePreserving orient (pairs.prod pairs) planes :=
  (Cube.join_preserving.prod Cube.join_preserving).comp
    ((Regroup.preserving (MeasurePreserving.id pairs)).comp (preserves.prod preserves))

def align : PairH →ₗᵢ[ℂ] QuadH := Lp.compMeasurePreservingₗᵢ ℂ _ orient_mp

theorem align_ae (p : PairH) : ∀ᵐ x ∂pairs.prod pairs, align p x = p (orient x) :=
  Lp.coeFn_compMeasurePreserving p orient_mp

theorem total_energy (x : Quad) :
    ‖(orient x).1‖^2 + ‖(orient x).2‖^2 =
    ‖x.1.1‖^2 + ‖x.1.2‖^2 + (‖x.2.1‖^2 + ‖x.2.2‖^2) := by
  simp only [orient,WithLp.prod_norm_sq_eq_of_L2,WithLp.toLp_fst,WithLp.toLp_snd]
  linear_combination frame_norm x.1 + frame_norm x.2

theorem same_momentum (x : Quad) :
    pairMomentum (orient (exchange x)) = pairMomentum (orient x) := by
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · apply WithLp.ofLp_injective 2
    apply Prod.ext <;> simp [pairMomentum,momentum,orient,exchange,frame] <;> ring
  · have h := (total_energy (exchange x)).trans
      ((show ‖(exchange x).1.1‖^2 + ‖(exchange x).1.2‖^2 +
        (‖(exchange x).2.1‖^2 + ‖(exchange x).2.2‖^2) =
        ‖x.1.1‖^2 + ‖x.1.2‖^2 + (‖x.2.1‖^2 + ‖x.2.2‖^2) by
          unfold exchange; ring).trans (total_energy x).symm)
    change -2*π*‖(orient (exchange x)).1‖^2 + -2*π*‖(orient (exchange x)).2‖^2 =
      -2*π*‖(orient x).1‖^2 + -2*π*‖(orient x).2‖^2
    rw [← mul_add,← mul_add,h]

theorem fixed {p : PairH} (hp : p ∈ gaussianPair Plane₂) :
    swap (align p) = align p := by
  obtain ⟨f,_,hf⟩ := gaussianPair_factored hp
  have he : ∀ᵐ x ∂pairs.prod pairs, align p x = f (pairMomentum (orient x)) := by
    filter_upwards [align_ae p,orient_mp.quasiMeasurePreserving.ae hf] with x hx hy
    exact hx.trans hy
  apply Lp.ext
  filter_upwards [swap_ae (align p),
    (exchange_preserving (volume: Measure ℝ) (volume: Measure ℝ)).quasiMeasurePreserving.ae he,
    he] with x hx h₁ h₂
  exact hx.trans (h₁.trans ((congrArg f (same_momentum x)).trans h₂.symm))

theorem align_product (v q : LineH) :
    align (tensor (Cube.separatedInput v q) (Cube.separatedInput v q)) =
      tensor (beam (tensor v v)) (beam (tensor q q)) := by
  let p := Cube.separatedInput v q
  have h : ∀ᵐ z ∂planes, tensor p p z = (v z.1.ofLp.1 * q z.1.ofLp.2) *
        (v z.2.ofLp.1 * q z.2.ofLp.2) := by
    filter_upwards [tensor_ae p p,Measure.quasiMeasurePreserving_fst.ae (Cube.factor_ae v q),
      Measure.quasiMeasurePreserving_snd.ae (Cube.factor_ae v q)] with z h₁ h₂ h₃
    exact h₁.trans (congrArg₂ (· * ·) h₂ h₃)
  have h' (w : LineH) : ∀ᵐ z ∂pairs, beam (tensor w w) z = w (frame z).1 * w (frame z).2 := by
    filter_upwards [beam_ae (tensor w w),preserves.quasiMeasurePreserving.ae (tensor_ae w w)]
      with z h₁ h₂
    exact h₁.trans h₂
  apply Lp.ext
  filter_upwards [align_ae (tensor p p),orient_mp.quasiMeasurePreserving.ae h,
    tensor_ae (beam (tensor v v)) (beam (tensor q q)),Measure.quasiMeasurePreserving_fst.ae (h' v),
    Measure.quasiMeasurePreserving_snd.ae (h' q)] with x h₁ h₂ h₃ h₄ h₅
  refine h₁.trans (h₂.trans (Eq.trans ?_ ((congrArg₂ (· * ·) h₄ h₅).symm.trans h₃.symm)))
  simp only [orient,WithLp.ofLp_toLp]
  ring

end Strichartz.Free.Gauss.Line.Fock
