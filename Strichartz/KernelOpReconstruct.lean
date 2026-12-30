module

public import Strichartz.KernelOpCompact
import all Strichartz.KernelOpCompact
public import Strichartz.OrthogonalEnergy
import all Strichartz.OrthogonalEnergy
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import all Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Subspace
import all Mathlib.Analysis.InnerProductSpace.Subspace

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Recovering the kernel from its singular system

Bessel's inequality gives a norm-convergent tensor series. Its associated
operator agrees with the given one on each singular vector and on their
orthogonal complement. An adjoint test and density then identify the kernel.
-/
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open InnerProductSpace
namespace Strichartz.KernelOp.System
variable {A B H : Type*} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
   [NormedAddCommGroup B] [InnerProductSpace ℂ B] [CompleteSpace B]
   [NormedAddCommGroup H] [InnerProductSpace ℂ H] {K : A → B → H}
   {ι : Type*} {e : ι → A} {v : ι → B} {a : ι → ℝ}

omit [CompleteSpace B] in
theorem paired (h : System K) (he : Orthonormal ℂ e) (hv : Orthonormal ℂ v) :
    Orthonormal ℂ (fun i => K (e i) (v i)) := by
  constructor
  · intro i
    rw [h.norm,he.norm_eq_one,hv.norm_eq_one,one_mul]
  · intro i j hij
    rw [h.pair,hv.2 hij,mul_zero]

theorem injective (h : System K) : Function.Injective h.transform := by
  intro f g hfg
  apply h.ext
  intro x y
  rw [← inner_conj_symm,← inner_conj_symm (K x y) g,← h.pairing,← h.pairing,hfg]

theorem determine [CompleteSpace A] {D : A →L[ℂ] B}
    (hd : ∀ i, D (e i) = 0) (hz : ∀ x, (∀ i, ⟪e i,x⟫_ℂ = 0) → D x = 0) :
    D = 0 := by
  have ha (y : B) : (ContinuousLinearMap.adjoint D) y = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    rw [D.adjoint_inner_right,hz,inner_zero_left]
    intro i
    rw [D.adjoint_inner_right,hd,inner_zero_left]
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℂ
  intro y
  rw [← D.adjoint_inner_right,ha,inner_zero_right,_root_.zero_apply,inner_zero_left]

theorem transfer_series (h : System K) {g : H}
    (hg : HasSum (fun i => (a i:ℂ) • K (e i) (v i)) g) (x : A) :
    HasSum (fun i => (a i:ℂ) • (⟪e i,x⟫_ℂ • v i)) (h.transform g x) := by
  have hm := ((ContinuousLinearMap.apply ℂ B x).comp h.transform).hasSum hg
  simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.apply_apply,map_smul,
    _root_.smul_apply,h.tensor_apply] using hm

theorem reconstruct [CompleteSpace A] [CompleteSpace H] (h : System K) (f : H)
    (he : Orthonormal ℂ e) (hv : Orthonormal ℂ v) (ha : ∀ i, 0 < a i)
    (hs : ∀ i, h.transform f (e i) = (a i:ℂ) • v i)
    (hz : ∀ u, (∀ i, ⟪e i,u⟫_ℂ = 0) → h.transform f u = 0) :
    HasSum (fun i => (a i:ℂ) • K (e i) (v i)) f ∧ HasSum (fun i => a i ^ 2) (‖f‖^2) := by
  classical
  have ho := h.paired he hv
  have hc (i : ι) : ⟪K (e i) (v i),f⟫_ℂ = (a i:ℂ) := by
    rw [← inner_conj_symm,← h.pairing,hs,inner_smul_left,
      inner_self_eq_one_of_norm_eq_one (hv.norm_eq_one i),mul_one,starRingEnd_self_apply]
  have ht : Summable (fun i => (a i:ℂ) • K (e i) (v i)) := by
    apply (ho.orthogonalFamily.summable_iff_norm_sq_summable (fun i => (a i:ℂ))).mpr
    simpa only [hc] using ho.inner_products_summable f
  obtain ⟨g,hg⟩ := ht
  have eq : h.transform f - h.transform g = 0 := by
    apply determine (e := e)
    · intro i
      rw [_root_.sub_apply,sub_eq_zero,hs]
      apply HasSum.unique _ (h.transfer_series hg (e i))
      refine (hasSum_ite_eq i ((a i:ℂ) • v i)).congr_fun fun j => ?_
      rw [orthonormal_iff_ite.mp he j i]
      by_cases hj : j = i
      · simp [hj]
      · simp [hj]
    · intro x hx
      rw [_root_.sub_apply,sub_eq_zero,hz x hx]
      apply HasSum.unique _ (h.transfer_series hg x)
      simpa only [hx,zero_smul,smul_zero] using (hasSum_zero (α := B) (β := ι))
  have hx := h.injective (sub_eq_zero.mp eq)
  subst g
  refine ⟨hg,?_⟩
  simpa only [Complex.norm_real,Real.norm_of_nonneg (ha _).le] using
    Strichartz.Space.orthogonal_energy ho hg

end Strichartz.KernelOp.System
