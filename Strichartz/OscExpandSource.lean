module

public import Strichartz.BasisIntegrals
import all Strichartz.BasisIntegrals
public import Strichartz.FactorFlow
import all Strichartz.FactorFlow

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Reconstruction from the finite set of planar projections. The
zero-frequency vacant slot contributes the zero input. -/
noncomputable section
open MeasureTheory Finset Filter
open scoped InnerProductSpace
namespace Strichartz.Free.Gauss.Signed.Coordinates
open Projection.Schur ProductL2 Line.Fock

variable {a : ℂ} {p : PlaneH} {hp : Width a p} (w : Coordinates hp)
    {N : ℕ} {G : H}

private theorem mode_self (i : Mode) (v : LineH) :
    embed (w.modes i) (project (w.modes i) (separatedInput (w.modes i) v)) =
      separatedInput (w.modes i) v := by
  by_cases hi : i.2.1 = 0 ∧ i.2.2 = 1
  · have he : w.modes i = 0 := by simp [modes,Angular.mode,hi]
    have hz : separatedInput 0 v = 0 :=
      norm_eq_zero.mp (by rw [factor_norm,norm_zero,zero_mul])
    rw [he,hz,project_zero,map_zero]
  · have hh : ‖w.modes i‖ = 1 :=
      Angular.occupied_norm (Basis.shifted hp.2.1 w.c) (Basis.shifted hp.2.1 w.d) w.norm i hi
    rw [Angular.project_product,inner_self_eq_norm_sq_to_K,hh,RCLike.ofReal_one,one_pow,one_smul]
    rfl

theorem reconstruct (hG : G ∈ w.spaceSpan N) :
    G = ∑ i ∈ modeBox N, separatedInput (w.modes i) (project (w.modes i) G) := by
  change G = ∑ i ∈ modeBox N, embed (w.modes i) ((embed (w.modes i)).adjoint G)
  unfold spaceSpan at hG
  induction hG using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨j,n⟩,⟨hj,_⟩,rfl⟩ := hx
    dsimp only at hj
    have hm : j ∈ modeBox N := by
      simp only [modeBox,mem_product,mem_range,mem_univ,and_true]
      omega
    rw [sum_eq_single_of_mem j hm]
    · exact (w.mode_self j (Basis.h hp.2.1 n)).symm
    · intro i _ hi
      have he : ⟪w.modes i,w.modes j⟫_ℂ = 0 :=
        Angular.orthogonal hp.2.1 w.c w.d w.norm i j hi
      change embed (w.modes i) (project (w.modes i)
        (separatedInput (w.modes j) (Basis.h hp.2.1 n))) = 0
      rw [Angular.project_product,he,zero_smul,map_zero]
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [map_add,sum_add_distrib]
    exact congrArg₂ (· + ·) hx hy
  | smul c x _ hx =>
    simp only [map_smul,← smul_sum]
    exact congrArg (c • ·) hx

private theorem slice_sum (t : ℝ) (f : Mode → H) (s : Finset Mode) :
    ∀ᵐ z : Lens.Space ∂volume, Free.U (∑ i ∈ s, f i) (t,z) =
      ∑ i ∈ s, Free.U (f i) (t,z) := by
  induction s using Finset.induction_on with
  | empty =>
    have hz : flow t 0 = 0 := norm_eq_zero.mp ((flow_norm t 0).trans norm_zero)
    simp only [sum_empty]
    filter_upwards [U_slice t 0,coord_volume.quasiMeasurePreserving.ae
      (Lp.coeFn_zero ℂ 2 (volume : Measure R3))] with z h₁ h₂
    rw [h₁,hz]
    exact h₂
  | @insert i s hi ih =>
    let g := ∑ j ∈ s, f j
    have h : flow t (f i + g) = flow t (f i) + flow t g := by
      simpa only [one_smul] using flow_linear t 1 1 (f i) g
    filter_upwards [ih,U_slice t (f i + g),U_slice t (f i),U_slice t g,
      coord_volume.quasiMeasurePreserving.ae (Lp.coeFn_add (flow t (f i)) (flow t g))]
      with z hz h₁ h₂ h₃ h₄
    rw [sum_insert hi,sum_insert hi,← hz,h₁,h,h₄,Pi.add_apply,h₂,h₃]

theorem slice_reconstruct (t : ℝ) (hG : G ∈ w.spaceSpan N) :
    ∀ᵐ z : Lens.Space ∂volume, Free.U G (t,z) =
      ∑ i ∈ modeBox N, planeFlow t (w.modes i) (WithLp.toLp 2 z.1) *
        lineFlow t (project (w.modes i) G) z.2 := by
  let P := fun i => separatedInput (w.modes i) (project (w.modes i) G)
  have hs := slice_sum t P (modeBox N)
  have hr : G = ∑ i ∈ modeBox N, P i := w.reconstruct hG
  rw [← hr] at hs
  have hf : ∀ᵐ z : Lens.Space ∂volume, ∀ i ∈ modeBox N,
      Free.U (P i) (t,z) = planeFlow t (w.modes i) (WithLp.toLp 2 z.1) *
        lineFlow t (project (w.modes i) G) z.2 :=
    (eventually_all_finset _).mpr fun i _ => flow_factor_coord t _ _
  filter_upwards [hs,hf] with z h₁ h₂
  exact h₁.trans (sum_congr rfl h₂)

end Strichartz.Free.Gauss.Signed.Coordinates
