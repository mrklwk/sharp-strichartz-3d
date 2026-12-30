module

public import Strichartz.LineFockAlign
import all Strichartz.LineFockAlign
public import Strichartz.DiagonalSpan
import all Strichartz.DiagonalSpan

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! A single reflection suffices for the sharp upper bound on the
tested planar moment. No expansion in Hermite modes is needed. -/
noncomputable section
open MeasureTheory Real Filter Submodule
open scoped InnerProductSpace ComplexConjugate Topology
namespace Strichartz.Free.Gauss.Line.Fock
open ProductL2

def reflect : QuadH →ₗᵢ[ℂ] QuadH := swapMap volume volume

def symmetric : Submodule ℂ PairH where
  carrier := {p | reflect (align p) = align p}
  zero_mem' := by simp
  add_mem' := by
    intro p q hp hq
    change reflect (align p) = align p at hp
    change reflect (align q) = align q at hq
    change reflect (align (p+q)) = align (p+q)
    rw [map_add,map_add,hp,hq]
  smul_mem' := by
    intro c p hp
    change reflect (align p) = align p at hp
    change reflect (align (c • p)) = align (c • p)
    rw [map_smul,map_smul,hp]

theorem projection_fixed (u : PairH) :
    reflect (align (projectOn (gaussianPair Plane₂) u)) = align (projectOn (gaussianPair Plane₂) u) := by
  have hc : IsClosed (symmetric : Set PairH) :=
    isClosed_eq (reflect.continuous.comp align.continuous) align.continuous
  have hs : (span ℂ (gaussianPair Plane₂)).topologicalClosure ≤ symmetric :=
    (span ℂ (gaussianPair Plane₂)).topologicalClosure_minimal
      (span_le.mpr fun _ hz => fixed hz) hc
  exact hs (((span ℂ (gaussianPair Plane₂)).topologicalClosure.orthogonalProjectionOnto u).property)

theorem reflection_bound (u : PairH) :
    ‖projectOn (gaussianPair Plane₂) u‖^2 ≤
      (‖u‖^2 + (⟪align u,reflect (align u)⟫_ℂ).re)/2 := by
  let p := projectOn (gaussianPair Plane₂) u
  have he : reflect (align p) = align p := projection_fixed u
  have hi : ⟪reflect (align u),align p⟫_ℂ = ⟪u,p⟫_ℂ := by
    rw [← he,LinearIsometry.inner_map_map,LinearIsometry.inner_map_map]
  have hp : (⟪u,p⟫_ℂ).re = ‖p‖^2 :=
    projectOn_pair (S := gaussianPair Plane₂) (u := u) (v := u) rfl
  have h := sq_nonneg ‖(align u + reflect (align u))-((2:ℂ) • align p)‖
  rw [norm_sub_sq (𝕜:=ℂ),norm_add_sq (𝕜:=ℂ),inner_smul_right,inner_add_left,hi,
    LinearIsometry.inner_map_map,norm_smul,Complex.norm_ofNat] at h
  simp only [LinearIsometry.norm_map, RCLike.re_to_complex, Complex.mul_re,
    Complex.re_ofNat, Complex.im_ofNat, Complex.add_re,hp] at h
  change ‖p‖^2 ≤ _
  linarith only [h]

theorem reflected_inner (p x : Row.K) (a b : LineH) :
    ⟪tensor p (tensor a b),swap (tensor x (tensor a b))⟫_ℂ =
      ⟪a,a⟫_ℂ * ⟪tensor (Row.B p b) b,x⟫_ℂ := by
  have ht := continuous_tensor pairs pairs
  have h₁ : Continuous (fun z : Row.K => swap (tensor z (tensor a b))) :=
    reflect.continuous.comp (ht.comp (continuous_id.prodMk continuous_const))
  apply (system (volume : Measure ℝ) (volume : Measure ℝ)).total_elim
    (fun z => ⟪tensor p (tensor a b),swap (tensor z (tensor a b))⟫_ℂ =
      ⟪a,a⟫_ℂ * ⟪tensor (Row.B p b) b,z⟫_ℂ)
  · exact isClosed_eq (continuous_const.inner h₁)
      (continuous_const.mul (continuous_const.inner continuous_id))
  · intro u w
    rw [swap_tensor]
    simp only [inner_tensor,Row.inner_B]
    ring
  · simp [swap,← tensorMap_apply]
  · intro x y h₁ h₂
    simp only [swap,← tensorMap_apply,map_add,LinearMap.add_apply,inner_add_right] at *
    linear_combination h₁ + h₂
  · intro u x h
    simp only [swap,← tensorMap_apply,map_smul,LinearMap.smul_apply,inner_smul_right] at *
    linear_combination u*h

theorem reflection_vacuum (p : Row.K) (q : LineH) (hq : ‖q‖ = 1) :
    (⟪tensor p (tensor q q),reflect (tensor p (tensor q q))⟫_ℂ).re = ‖Row.B p q‖^2 := by
  change (⟪tensor p (tensor q q),swap (tensor p (tensor q q))⟫_ℂ).re = _
  rw [reflected_inner,Row.sqE,hq,one_pow,Complex.ofReal_one,one_mul,
    ← Row.B_inner,Row.sqE,Complex.ofReal_re]

variable {a : ℂ} (ha : 0 < a.re)
theorem diagonal (v : LineH) :
    tested v (unitPacket ha 0) ≤ (‖v‖^4 + ‖vacuum ha v‖^2)/2 := by
  let q := unitPacket ha 0
  have hq : ‖q‖ = 1 := (unit_width ha 0).1
  have hb : beam (tensor q q) = tensor q q := by
    have hzero : √2 • (0:ℂ) = 0 := by rw [Complex.real_smul,mul_zero]
    unfold q; rw [unit_beam,hzero]
  have h := reflection_bound (tensor (Cube.separatedInput v q) (Cube.separatedInput v q))
  rw [norm_tensor,Cube.factor_norm,hq,mul_one,align_product,hb,reflection_vacuum _ q hq] at h
  rw [tested,Smooth.pair_generators_eq]
  rw [show ‖v‖^4 = (‖v‖*‖v‖)^2 by ring]
  exact h

end Strichartz.Free.Gauss.Line.Fock
