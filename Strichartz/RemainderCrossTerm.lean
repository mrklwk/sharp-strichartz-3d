module

public import Strichartz.SchmidtCoefficients
import all Strichartz.SchmidtCoefficients
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import all Mathlib.Algebra.Order.BigOperators.Ring.Finset

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The two cross-term bounds for the actual infinite Schmidt remainder.
The first uses Bessel's inequality in the line variable. -/
noncomputable section
open MeasureTheory Real Filter
open scoped InnerProductSpace ComplexConjugate Topology
namespace Strichartz.Free
open ProductL2 Lens
set_option maxHeartbeats 1600000

def planarProjectionMap (g : PlaneH) : PlaneH →L[ℂ] PairH :=
  (pairProjectionRight (Collision.generators Plane₂) g).mkContinuous ‖g‖
    (fun p => (projectOn_bound _ (tensor g p)).trans_eq (norm_tensor g p))

def planarCrossMap (g : PlaneH) : PlaneH →L[ℂ] ℂ :=
  (innerSL ℂ (pairProj (Collision.generators Plane₂) g g)).comp (planarProjectionMap g)

theorem planarCrossMap_apply (g p : PlaneH) :
    planarCrossMap g p=∫ z, planarWeightedPair g g p z ∂angle.prod volume :=
  (planar_weighted_pairing g g p).2.symm

theorem complex_sum_cauchy {ι : Type} (s : Finset ι) (a b : ι → ℂ) :
    ‖∑ i ∈ s, a i*b i‖^2 ≤ (∑ i ∈ s, ‖a i‖^2)*(∑ i ∈ s, ‖b i‖^2) := by
  have h : ‖∑ i ∈ s, a i*b i‖ ≤ ∑ i ∈ s, ‖a i‖*‖b i‖ := by
    simpa only [norm_mul] using norm_sum_le s (fun i => a i*b i)
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq s (fun i => ‖a i‖) (fun i => ‖b i‖))

namespace Decomposition
variable {F : H} {ι : Type} (d : Decomposition F ι)
local notation "o₁" => (Sum.inl () : Unit ⊕ ι)

theorem remainder_line_bessel (G : LineH) (hG : ‖G‖=1) (s : Finset ι) :
    (∑ i ∈ s, ‖⟪G,d.v (.inr i)⟫_ℂ‖^2) ≤ 1-d.lineHit G^2 := by
  classical
  have h := d.line.sum_inner_products_le (s:=insert o₁ (s.image Sum.inr)) G
  rw [Finset.sum_insert (by simp),Finset.sum_image
    (fun i _ j _ hij => Sum.inr_injective hij),hG,one_pow] at h
  have he : (∑ i ∈ s, ‖⟪d.v (.inr i),G⟫_ℂ‖^2)=
      ∑ i ∈ s, ‖⟪G,d.v (.inr i)⟫_ℂ‖^2 := by
    apply Finset.sum_congr rfl
    intro i _
    rw [norm_inner_symm]
  rw [he] at h
  exact le_sub_iff_add_le.mpr (by simpa only [lineHit,add_comm] using h)

variable [Nonempty ι]

theorem remainder_coefficient_bound (G : LineH) (hG : ‖G‖=1) :
    ‖planeCoefficient G d.R‖^2 ≤ 1-d.lineHit G^2 := by
  have h := d.remainder_coefficient_energy G
  apply le_of_tendsto h
  apply Eventually.of_forall
  intro s
  refine (Finset.sum_le_sum (fun i hi => ?_)).trans (d.remainder_line_bessel G hG s)
  have hb := le_hasSum d.normalized_remainder_mass i (fun _ _ => sq_nonneg _)
  exact (mul_le_mul_of_nonneg_right hb (sq_nonneg _)).trans_eq (one_mul _)

omit [Nonempty ι] in
theorem remainder_cross_series (G : LineH) :
    HasSum (fun i : ι => ((d.b i:ℂ)*⟪G,d.v (.inr i)⟫_ℂ)*
      planarCrossMap (d.g o₁) (d.g (.inr i)))
      (planarCrossMap (d.g o₁) (planeCoefficient G d.R)) := by
  have h := (planarCrossMap (d.g o₁)).hasSum (d.remainder_coefficient_series G)
  simpa only [map_smul,smul_eq_mul] using h

theorem remainder_cross_total (G : LineH) (hG : ‖G‖=1) :
    ‖planarCrossMap (d.g o₁) (planeCoefficient G d.R)‖^2 ≤
      Stability.D (d.g o₁)*(1-d.lineHit G^2)*(1/2-d.mixedPlane) := by
  classical
  let U := 1-d.lineHit G^2
  let D := Stability.D (d.g o₁)
  have hU : 0 ≤ U := by
    simpa only [Finset.sum_empty] using d.remainder_line_bessel G hG ∅
  have hi (i : ι) : ‖planarCrossMap (d.g o₁) (d.g (.inr i))‖^2 ≤
      D*(1/2-d.X o₁ (.inr i)) := by
    have h := planar_cross_deficit (d.plane.norm_eq_one o₁)
      (d.plane.inner_eq_zero (by simp : o₁≠Sum.inr i))
    rw [d.plane.norm_eq_one,one_pow,← planarCrossMap_apply] at h
    exact h
  have hf (s : Finset ι) :
      ‖∑ i ∈ s, ((d.b i:ℂ)*⟪G,d.v (.inr i)⟫_ℂ)*
        planarCrossMap (d.g o₁) (d.g (.inr i))‖^2 ≤
        U*D*(∑ i ∈ s, d.b i^2*(1/2-d.X o₁ (.inr i))) := by
    have h := complex_sum_cauchy s (fun i => ⟪G,d.v (.inr i)⟫_ℂ)
      (fun i => (d.b i:ℂ)*planarCrossMap (d.g o₁) (d.g (.inr i)))
    have he : (∑ i ∈ s, ⟪G,d.v (.inr i)⟫_ℂ*
        ((d.b i:ℂ)*planarCrossMap (d.g o₁) (d.g (.inr i))))=
        ∑ i ∈ s, ((d.b i:ℂ)*⟪G,d.v (.inr i)⟫_ℂ)*
          planarCrossMap (d.g o₁) (d.g (.inr i)) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [he] at h
    have hB : (∑ i ∈ s, ‖(d.b i:ℂ)*planarCrossMap (d.g o₁) (d.g (.inr i))‖^2) ≤
        D*(∑ i ∈ s, d.b i^2*(1/2-d.X o₁ (.inr i))) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      simp only [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
      exact (mul_le_mul_of_nonneg_left (hi i) (sq_nonneg _)).trans_eq (by ring)
    calc
      _ ≤ _ := h
      _ ≤ U*(∑ i ∈ s, ‖(d.b i:ℂ)*planarCrossMap (d.g o₁) (d.g (.inr i))‖^2) :=
        mul_le_mul_of_nonneg_right (d.remainder_line_bessel G hG s)
          (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
      _ ≤ U*(D*∑ i ∈ s, d.b i^2*(1/2-d.X o₁ (.inr i))) :=
        mul_le_mul_of_nonneg_left hB hU
      _ = _ := by ring
  have h := le_of_tendsto_of_tendsto' ((d.remainder_cross_series G).norm.pow 2)
    (d.normalized_remainder_deficit.mul_left (U*D))
    (fun s => by simpa only [Finset.mul_sum] using hf s)
  convert h using 1
  ring

omit [Nonempty ι] in
theorem remainder_cross_ground (G : LineH) :
    ‖planarCrossMap (d.g o₁) (planeCoefficient G d.R)‖^2 ≤
      Stability.D (d.g o₁)*(‖planeCoefficient G d.R‖^2/2-
        ∫ z, fourthField (d.g o₁) (planeCoefficient G d.R) z ∂angle.prod volume) := by
  rw [planarCrossMap_apply]
  exact planar_cross_deficit (d.plane.norm_eq_one o₁) (d.remainder_coefficient_orthogonal G)

theorem remainder_coefficient_zero (G : LineH) (hG : ‖G‖=1)
    (h : d.lineHit G^2=1) : planeCoefficient G d.R=0 := by
  have he := d.remainder_coefficient_bound G hG
  rw [h,sub_self] at he
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm he (sq_nonneg _)))

theorem remainder_cross_budget (G : LineH) (hG : ‖G‖=1)
    (hU : 0 < 1-d.lineHit G^2) (hD : 0 < Stability.D (d.g o₁)) :
    ∃ b : ℝ, 0 ≤ b ∧ b ≤ 1/2-d.mixedPlane ∧
      ‖planarCrossMap (d.g o₁) (planeCoefficient G d.R)‖^2=
        Stability.D (d.g o₁)*(1-d.lineHit G^2)*b ∧
      b ≤ (‖planeCoefficient G d.R‖^2/2-
        ∫ z, fourthField (d.g o₁) (planeCoefficient G d.R) z ∂angle.prod volume)/
          (1-d.lineHit G^2) ∧ 2*b ≤ ‖planeCoefficient G d.R‖^2/(1-d.lineHit G^2) := by
  let I := ‖planarCrossMap (d.g o₁) (planeCoefficient G d.R)‖^2
  let D := Stability.D (d.g o₁)
  let U := 1-d.lineHit G^2
  let e := ‖planeCoefficient G d.R‖^2
  let y := ∫ z, fourthField (d.g o₁) (planeCoefficient G d.R) z ∂angle.prod volume
  have hy : 0 ≤ y := integral_nonneg fun z => by
    unfold fourthField Strichartz.Space.plane
    positivity
  have hd : 0 < D := hD
  have hu : 0 < U := hU
  have ht : I ≤ D*U*(1/2-d.mixedPlane) := d.remainder_cross_total G hG
  have hg : I ≤ D*(e/2-y) := d.remainder_cross_ground G
  have hb : I/(D*U) ≤ (e/2-y)/U := by
    rw [div_le_div_iff₀ (mul_pos hd hu) hu]
    nlinarith only [mul_le_mul_of_nonneg_right hg hu.le]
  refine ⟨I/(D*U),div_nonneg (sq_nonneg _) (mul_pos hd hu).le,
    (div_le_iff₀ (mul_pos hd hu)).mpr (by simpa only [mul_comm] using ht),
    (mul_div_cancel₀ I (mul_ne_zero hd.ne' hu.ne')).symm,hb,?_⟩
  have he : (e/2-y)/U ≤ (e/2)/U :=
    div_le_div_of_nonneg_right (sub_le_self _ hy) hu.le
  change 2*(I/(D*U)) ≤ e/U
  calc
    _ ≤ 2*((e/2)/U) := mul_le_mul_of_nonneg_left (hb.trans he) (by norm_num)
    _ = e/U := by ring

end Decomposition
end Strichartz.Free
