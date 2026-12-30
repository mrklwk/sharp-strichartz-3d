module

public import Strichartz.SixRadialPacket
import all Strichartz.SixRadialPacket
public import Strichartz.BasisLine
import all Strichartz.BasisLine

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-!
# Partial contractions against radial packets

The tensor embedding in either slot is bounded by the norm of the
fixed vector. Its adjoint gives a contraction for arbitrary L² data.
-/
noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace
namespace Strichartz.Free.Six.Radial
open ProductL2

abbrev Full := Lp ℂ 2 ((volume : Measure Plane₂).prod halfLine)

def column (v : RadialH) : PlaneH →L[ℂ] Full :=
  ((tensorMap volume halfLine).flip v).mkContinuous ‖v‖
    (fun x => (norm_tensor x v).trans_le (mul_comm _ _).le)

def row (u : PlaneH) : RadialH →L[ℂ] Full :=
  (tensorMap volume halfLine u).mkContinuous ‖u‖ (fun y => (norm_tensor u y).le)

def R (n : ℕ) (A B : ℝ) (F : Full) (q : ℝ × ℝ) : PlaneH :=
  (column (packet n A B q.1 q.2)).adjoint F

def slice (F : Full) (u : PlaneH) : RadialH := (row u).adjoint F

theorem R_inner (n : ℕ) (A B : ℝ) (F : Full) (q : ℝ × ℝ) (u : PlaneH) :
    ⟪R n A B F q,u⟫_ℂ = ⟪F,tensor u (packet n A B q.1 q.2)⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_left _ _ _

theorem inner_R (n : ℕ) (A B : ℝ) (F : Full) (q : ℝ × ℝ) (u : PlaneH) :
    ⟪u,R n A B F q⟫_ℂ = ⟪tensor u (packet n A B q.1 q.2),F⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_right _ _ _

theorem slice_inner (F : Full) (u : PlaneH) (v : RadialH) :
    ⟪slice F u,v⟫_ℂ = ⟪F,tensor u v⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_left _ _ _

theorem inner_slice (F : Full) (u : PlaneH) (v : RadialH) :
    ⟪v,slice F u⟫_ℂ = ⟪tensor u v,F⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_right _ _ _

theorem inner_R_coefficient (n : ℕ) (A B : ℝ) (F : Full) {q : ℝ × ℝ}
    (hq : 0 < q.1) (u : PlaneH) :
    ⟪u,R n A B F q⟫_ℂ = coefficient n A B (slice F u) q.1 q.2 := by
  rw [coefficient_inner _ _ _ _ hq,inner_R,inner_slice]

/-- A countable Hilbert basis made of products of line Hermites. -/
def planeBasis : HilbertBasis (ℕ × ℕ) ℂ PlaneH := by
  let e := Gauss.Line.Fock.Basis.h (a := (1:ℂ)) (by simp)
  let v := fun k : ℕ × ℕ => Cube.separatedInput (e k.1) (e k.2)
  have ho : Orthonormal ℂ v := (tensor_orthonormal e.orthonormal e.orthonormal).comp_linearIsometry
    Cube.joinL2.toLinearIsometry
  have ht : Tight v := Gauss.Signed.plane_tight (basis_tight e) (basis_tight e)
  refine HilbertBasis.mkOfOrthogonalEqBot ho ?_
  rw [Submodule.eq_bot_iff]
  intro f hf
  refine ht.ext_zero fun i => ?_
  rw [inner_eq_zero_symm]
  exact (Submodule.mem_orthogonal _ f).mp hf _ (Submodule.subset_span ⟨i,rfl⟩)

theorem slice_sum (F : Full) :
    HasSum (fun i => ‖slice F (planeBasis i)‖^2) (‖F‖^2) := by
  obtain ⟨_,b,_⟩ := exists_hilbertBasis ℂ RadialH
  have hs := (basis_tight planeBasis).tensor_product (basis_tight b) F
  apply hs.prod_fiberwise
  intro i
  exact (basis_tight b (slice F (planeBasis i))).congr_fun fun j => by rw [slice_inner]

theorem positive_ae : ∀ᵐ q ∂parameters, 0 < q.1 :=
  Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)

theorem R_measurable (n : ℕ) (A B : ℝ) (F : Full) : StronglyMeasurable (R n A B F) := by
  let f (i : ℕ × ℕ) (q : ℝ × ℝ) :=
    (planeBasis.repr (R n A B F q) i) • planeBasis i
  have hm (i : ℕ × ℕ) : StronglyMeasurable (f i) := by
    have he : (fun q => planeBasis.repr (R n A B F q) i) =
        {q : ℝ × ℝ | 0 < q.1}.indicator
          (Function.uncurry (coefficient n A B (slice F (planeBasis i)))) := by
      ext q
      rw [HilbertBasis.repr_apply_apply]
      by_cases hq : 0 < q.1
      · rw [inner_R_coefficient _ _ _ _ hq,indicator_of_mem (show q ∈ {p : ℝ × ℝ | 0 < p.1} from hq)]
        rfl
      · rw [indicator_of_notMem (show q ∉ {p : ℝ × ℝ | 0 < p.1} from hq),inner_R,packet,dif_neg hq,← tensorMap_apply,
          map_zero,inner_zero_left]
    exact (show StronglyMeasurable (fun q => planeBasis.repr (R n A B F q) i) by
      rw [he]
      exact (coefficient_measurable _ _ _ _).stronglyMeasurable.indicator
        (measurableSet_lt measurable_const measurable_fst)).smul_const _
  refine stronglyMeasurable_of_tendsto atTop
    (f := fun s : Finset (ℕ × ℕ) => ∑ i ∈ s, f i)
    (fun s => s.stronglyMeasurable_sum fun i _ => hm i) (tendsto_pi_nhds.mpr fun q => ?_)
  simp only [Finset.sum_apply]
  exact planeBasis.hasSum_repr (R n A B F q)

end Strichartz.Free.Six.Radial
