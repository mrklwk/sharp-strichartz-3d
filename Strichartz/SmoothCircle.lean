module

public import Strichartz.OptimalRotation
import all Strichartz.OptimalRotation
public import Strichartz.RotateTotal
import all Strichartz.RotateTotal
public import Strichartz.MomentumIdentities
import all Strichartz.MomentumIdentities
public import Strichartz.SmoothPlaneEquiv
import all Strichartz.SmoothPlaneEquiv
public import Strichartz.SmoothSequence
import all Strichartz.SmoothSequence

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Maximizers at an optimal rotation and their averaged planar masses -/
noncomputable section
open MeasureTheory
namespace Strichartz.Free
open Lens
namespace Variational

theorem J_rotate (B : Rotation) (f : H) : J (rotate B f) = J f := by
  unfold J
  rw [(total_real (measurable_U _)).1,rotate_total,(total_real (measurable_U _)).1]

theorem rotated_maximizer {n : ℕ} {f : H} (hm : SmoothMax.Maximizer J (A n) f)
    (B : Rotation) : SmoothMax.Maximizer J (A n) (rotate B f) := by
  refine ⟨(rotate_norm B f).trans hm.1,fun g hg => ?_⟩
  unfold A
  rw [Smooth.approx_rotate, J_rotate]
  exact hm.2 g hg

theorem exists_optimal (n : ℕ) : ∃ f, SmoothMax.Maximizer J (A n) f ∧ OptimalPlane f := by
  obtain ⟨f,hf⟩ := exists_regularized n
  obtain ⟨B,hB⟩ := plane_exists f
  exact ⟨_,rotated_maximizer hf B,hB⟩

end Variational
end Strichartz.Free
namespace Strichartz.Free.Decomposition
open Lens
variable {F : H} {ι : Type} (d : Decomposition F ι)

def Xfield (i j : Unit ⊕ ι) (z : ℝ × Plane) :=
  Space.plane (planeOsc (d.g i) z.1) z.2 * ‖planeOsc (d.g j) z.1 z.2‖^2

def X (i j : Unit ⊕ ι) := ∫ z, d.Xfield i j z ∂angle.prod volume

theorem X_nonneg (i j : Unit ⊕ ι) : 0 ≤ d.X i j := by
  apply integral_nonneg
  intro z
  dsimp only [Pi.zero_apply,Xfield,Space.plane]
  positivity

theorem X_symm (i j : Unit ⊕ ι) : d.X i j = d.X j i := by
  apply integral_congr_ae
  filter_upwards with z
  unfold Xfield Space.plane
  exact mul_right_comm _ _ _

theorem X_psd (hi : ∀ i j, Integrable (d.Xfield i j) (angle.prod volume))
    (S : Finset (Unit ⊕ ι)) (w : Unit ⊕ ι → ℝ) :
    0 ≤ ∑ i ∈ S, ∑ j ∈ S, w i * w j * d.X i j := by
  let f := fun i j z => w i * w j * d.Xfield i j z
  have hf (i j) : Integrable (f i j) (angle.prod volume) :=
    (hi i j).const_mul (w i * w j)
  have hp (z) : 0 ≤ ∑ i ∈ S, ∑ j ∈ S, f i j z := by
    let r := fun i => w i * ‖planeOsc (d.g i) z.1 z.2‖^2
    have he : (∑ i ∈ S, ∑ j ∈ S, f i j z) = 2 * Real.pi * (∑ i ∈ S, r i)^2 := by
      rw [sq,Finset.sum_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      dsimp only [f,r,Xfield,Space.plane]
      ring
    rw [he]
    positivity
  have h := integral_nonneg (μ := angle.prod (volume : Measure Plane))
    (f := fun z => ∑ i ∈ S, ∑ j ∈ S, f i j z) hp
  rw [integral_finsetSum S (fun i _ => integrable_finsetSum S (fun j _ => hf i j))] at h
  simpa only [integral_finsetSum S (fun j _ => hf _ j),f,integral_const_mul,X] using h

variable (X : (Unit ⊕ ι) → (Unit ⊕ ι) → ℝ)
def circleBound :=
  (∑' ij : (Unit ⊕ ι) × (Unit ⊕ ι), d.a ij.1 ^ 2 * d.a ij.2 ^ 2 * X ij.1 ij.2) ≤ purity F

end Strichartz.Free.Decomposition

/-! # Passing a finite perpendicular-circle identity to an arbitrary Schmidt series

Joint continuity and compactness make the upper bound uniform over
rotations in a neighbourhood of a maximizing input. This also bounds
every finite sub-sum over pairs, proving actual summability.
-/
open MeasureTheory Filter
open scoped Topology
namespace Strichartz.Free
open Lens

theorem continuous_rotate_joint : Continuous (fun p : H × Rotation => rotate p.2 p.1) := by
  let g := fun A : Rotation => (⟨A,A.continuous⟩ : C(R3,R3))
  have hg : Continuous g :=
    ContinuousMap.continuous_of_continuous_uncurry g
      ((rotation_inducing.continuous.comp continuous_fst).clm_apply continuous_snd)
  exact continuous_fst.compMeasurePreservingLp (hg.comp continuous_snd)
    (fun p => p.2.measurePreserving) (by norm_num)

private theorem compact_nearby {W Y : Type} [TopologicalSpace W] [TopologicalSpace Y]
    [CompactSpace Y] {P : W × Y → ℝ} (hp : Continuous P) {f : W} {c : ℝ}
    (hc : ∀ y, P (f,y) < c) : ∀ᶠ g in 𝓝 f, ∀ y : Y, P (g,y) < c := by
  have hs : ({f} : Set W) ×ˢ (Set.univ : Set Y) ⊆ P ⁻¹' Set.Iio c := by
    rintro ⟨g,y⟩ ⟨(rfl : g = f),_⟩
    exact hc y
  obtain ⟨u,v,hu,_,hf,hv,h⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ (isOpen_Iio.preimage hp) hs
  refine eventually_of_mem (hu.mem_nhds (Set.singleton_subset_iff.mp hf)) fun g hg y => ?_
  exact h (Set.mk_mem_prod hg (hv (Set.mem_univ y)))

theorem OptimalPlane.nearby {F : H} (ho : OptimalPlane F) {c : ℝ} (hc : purity F < c) :
    ∀ᶠ f in 𝓝 F, ∀ A : Rotation, purity (rotate A f) < c := by
  let P := fun p : H × Rotation => purity (rotate p.2 p.1)
  have hp : Continuous P :=
    (ProductL2.continuous_purity _ _).comp (joinL2.symm.continuous.comp continuous_rotate_joint)
  exact compact_nearby hp (fun A => (ho A).trans_lt hc)

namespace Decomposition
variable {F : H} {ι : Type} (d : Decomposition F ι)

def «partial» (S : Finset (Unit ⊕ ι)) : H :=
  ∑ i ∈ S, (d.a i:ℂ) • separatedInput (d.g i) (d.v i)

theorem tendsto_partial : Tendsto d.partial atTop (𝓝 F) := d.series

def circleIdentity (A : ℝ → Rotation) : Prop :=
  ∀ S : Finset (Unit ⊕ ι), (∑ i ∈ S, ∑ j ∈ S, d.a i^2 * d.a j^2 * d.X i j) =
    ∫ θ, purity (rotate (A θ) (d.partial S)) ∂angle

theorem circlePairs_le (ho : OptimalPlane F) {A : ℝ → Rotation} (hc : d.circleIdentity A)
    (T : Finset ((Unit ⊕ ι) × (Unit ⊕ ι))) :
    (∑ ij ∈ T, d.a ij.1^2 * d.a ij.2^2 * d.X ij.1 ij.2) ≤ purity F := by
  apply le_of_forall_gt_imp_ge_of_dense
  intro c hc'
  have hc0 := (d.fourth.nonneg (fun i => by positivity)).trans hc'.le
  have ht : Tendsto (fun S : Finset (Unit ⊕ ι) => S ×ˢ S) atTop atTop :=
    tendsto_finsetProd_atTop.comp tendsto_atTop_diagonal
  obtain ⟨S,hS,hb⟩ := ((ht.eventually (eventually_ge_atTop T)).and
    (d.tendsto_partial.eventually (ho.nearby hc'))).exists
  refine (Finset.sum_le_sum_of_subset_of_nonneg hS (fun ij _ _ =>
    mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (d.X_nonneg ij.1 ij.2))).trans ?_
  rw [Finset.sum_product,hc S]
  by_cases hi : Integrable (fun θ => purity (rotate (A θ) (d.partial S))) angle
  · have hm := integral_mono hi (integrable_const c) (fun θ => (hb (A θ)).le)
    simpa using hm
  · rw [integral_undef hi]
    exact hc0

theorem circleSummable_of_identity (ho : OptimalPlane F) {A : ℝ → Rotation}
    (hc : d.circleIdentity A) :
    Summable (fun ij : (Unit ⊕ ι) × (Unit ⊕ ι) => d.a ij.1^2 * d.a ij.2^2 * d.X ij.1 ij.2) :=
  summable_of_sum_le (fun ij => mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (d.X_nonneg ij.1 ij.2)) (d.circlePairs_le ho hc)

theorem circleBound_of_identity (ho : OptimalPlane F) {A : ℝ → Rotation}
    (hc : d.circleIdentity A) : d.circleBound d.X :=
  (d.circleSummable_of_identity ho hc).tsum_le_of_sum_le (d.circlePairs_le ho hc)

end Decomposition
end Strichartz.Free

/-! # Finite diagonal averages of an exchange kernel -/
open MeasureTheory
open scoped InnerProductSpace
namespace Strichartz.Free
open Lens ProductL2

theorem integrate_diagonal_sum {J : Type} (T : Finset J) (b X : J → ℝ)
    (K : J → J → ℝ → ℂ) (hi : ∀ i j, Integrable (K i j) angle)
    (hd : ∀ i, (∫ θ, K i i θ ∂angle) = (X i : ℂ))
    (hz : ∀ i j, i ≠ j → (∫ θ, K i j θ ∂angle) = 0) :
    (∫ θ, (∑ i ∈ T, ∑ j ∈ T, (b i : ℂ) * ((b j : ℂ) * K i j θ)).re ∂angle)
      = ∑ i ∈ T, b i^2 * X i := by
  let f := fun i j θ => (b i : ℂ) * ((b j : ℂ) * K i j θ)
  have hf (i j) : Integrable (f i j) angle := ((hi i j).const_mul _).const_mul _
  have hr (i) : Integrable (fun θ => ∑ j ∈ T, f i j θ) angle :=
    integrable_finsetSum T fun j _ => hf i j
  have hs : Integrable (fun θ => ∑ i ∈ T, ∑ j ∈ T, f i j θ) angle :=
    integrable_finsetSum T fun i _ => hr i
  have he (i j) : (∫ θ, f i j θ ∂angle) =
      (b i : ℂ) * ((b j : ℂ) * (∫ θ, K i j θ ∂angle)) := by
    exact (integral_const_mul (b i : ℂ) (fun θ => (b j : ℂ) * K i j θ)).trans
      (congrArg (fun z => (b i : ℂ) * z) (integral_const_mul (b j : ℂ) (K i j)))
  refine (integral_re hs).trans ?_
  change (∫ θ, ∑ i ∈ T, ∑ j ∈ T, f i j θ ∂angle).re = _
  rw [integral_finsetSum T (fun i _ => hr i),Complex.re_sum]
  refine Finset.sum_congr rfl fun i h => ?_
  rw [integral_finsetSum T (fun j _ => hf i j),Finset.sum_eq_single_of_mem i h]
  · rw [he,hd,← mul_assoc,← sq,← Complex.ofReal_pow,
      ← Complex.ofReal_mul,Complex.ofReal_re]
  · intro j _ hji
    rw [he,hz i j (Ne.symm hji),mul_zero,mul_zero]

theorem purity_sum_expand {J : Type} (T : Finset J) (a : J → ℝ) (e : J → SplitH) :
    ProductL2.purity (∑ i ∈ T, (a i : ℂ) • e i) =
      (∑ ij ∈ T ×ˢ T, ∑ kl ∈ T ×ˢ T,
        ((a ij.1 * a ij.2 : ℝ) : ℂ) * (((a kl.1 * a kl.2 : ℝ) : ℂ) *
          ⟪tensor (e ij.1) (e ij.2), swap (tensor (e kl.1) (e kl.2))⟫_ℂ)).re := by
  let b := fun ij : J × J => ((a ij.1 * a ij.2 : ℝ) : ℂ)
  let v := fun ij : J × J => tensor (e ij.1) (e ij.2)
  have ht : tensor (∑ i ∈ T, (a i : ℂ) • e i) (∑ i ∈ T, (a i : ℂ) • e i) =
      ∑ ij ∈ T ×ˢ T, b ij • v ij := by
    rw [tensor_sum,Finset.sum_product]
    simp only [b,v,Complex.ofReal_mul]
  unfold ProductL2.purity swap
  rw [ht,sum_inner]
  simp only [map_sum,map_smul,inner_sum,inner_smul_left,inner_smul_right,
    b,v,Complex.conj_ofReal]
  apply congrArg Complex.re
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

end Strichartz.Free

/-! # The perpendicular-circle identity from the averaged exchange law -/
open MeasureTheory
open scoped InnerProductSpace
namespace Strichartz.Free
open Lens ProductL2

namespace Decomposition
variable {F : H} {ι : Type} (d : Decomposition F ι)

theorem rotate_partial (B : Rotation) (T : Finset (Unit ⊕ ι)) :
    joinL2.symm (rotate B (d.partial T)) =
      ∑ i ∈ T, (d.a i : ℂ) • joinL2.symm (rotate B (separatedInput (d.g i) (d.v i))) := by
  let L := joinL2.symm.toLinearIsometry.comp
    (Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ B B.measurePreserving)
  change L (∑ i ∈ T, (d.a i : ℂ) • separatedInput (d.g i) (d.v i)) =
    ∑ i ∈ T, (d.a i : ℂ) • L (separatedInput (d.g i) (d.v i))
  simp only [map_sum,map_smul]

theorem exchange_identity {A : ℝ → Rotation} {S : Set PlaneH}
    (hP : PlaneProjection S) (he : ExchangeLaw A S) : d.circleIdentity A := by
  classical
  intro T
  let b := fun ij : (Unit ⊕ ι) × (Unit ⊕ ι) => d.a ij.1 * d.a ij.2
  let X' := fun ij : (Unit ⊕ ι) × (Unit ⊕ ι) => d.X ij.1 ij.2
  let K := fun ij kl : (Unit ⊕ ι) × (Unit ⊕ ι) => fun θ =>
    exchangeCoeff (A θ) (d.g ij.1) (d.g ij.2) (d.g kl.1) (d.g kl.2)
      (d.v ij.1) (d.v ij.2) (d.v kl.1) (d.v kl.2)
  have hi (ij kl) : Integrable (K ij kl) angle :=
    (he (d.g ij.1) (d.g ij.2) (d.g kl.1) (d.g kl.2)
      (d.v ij.1) (d.v ij.2) (d.v kl.1) (d.v kl.2)).1
  have hd (ij) : (∫ θ, K ij ij θ ∂angle) = (X' ij : ℂ) := by
    have hx : X' ij = ‖pairProj S (d.g ij.1) (d.g ij.2)‖^2 := (hP _ _).2
    unfold K
    rw [(he _ _ _ _ _ _ _ _).2,hx]
    simp [inner_self_eq_norm_sq_to_K,d.line.norm_eq_one]
  have hz (ij kl) (h : ij ≠ kl) : (∫ θ, K ij kl θ ∂angle) = 0 := by
    unfold K
    rw [(he _ _ _ _ _ _ _ _).2]
    by_cases e : ij.1 = kl.1
    · have en : ij.2 ≠ kl.2 := fun e' => h (Prod.ext e e')
      rw [d.line.2 en,mul_zero,zero_mul]
    · rw [d.line.2 e,zero_mul,zero_mul]
  have hs := integrate_diagonal_sum (T ×ˢ T) b X' K hi hd hz
  have ht : (∑ ij ∈ T ×ˢ T, b ij ^ 2 * X' ij) =
      ∑ i ∈ T, ∑ j ∈ T, d.a i^2 * d.a j^2 * d.X i j := by
    rw [Finset.sum_product]
    simp only [b,X',mul_pow]
  rw [← ht,← hs]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun θ => ?_
  dsimp only [Strichartz.Free.purity]
  rw [d.rotate_partial]
  exact (purity_sum_expand T d.a
    (fun i => joinL2.symm (rotate (A θ) (separatedInput (d.g i) (d.v i))))).symm

end Decomposition
end Strichartz.Free
