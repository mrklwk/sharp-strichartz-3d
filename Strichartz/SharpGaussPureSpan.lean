module

public import Strichartz.SharpGaussPurePacket
import all Strichartz.SharpGaussPurePacket
public import Strichartz.SharpGaussInner
import all Strichartz.SharpGaussInner

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Holomorphic extensions for finite combinations of translated packets -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace
namespace Strichartz.Free.Gauss
open Lens

private theorem slice_linear (t : ℝ) (u v : H) (l m : ℂ) :
    ∀ᵐ x ∂(volume : Measure Lens.Space),
      U (l • u + m • v) (t,x) = l*U u (t,x) + m*U v (t,x) := by
  have he : ∀ᵐ x ∂volume,
      flow t (l • u + m • v) x = l * flow t u x + m * flow t v x := by
    rw [flow_linear]
    filter_upwards [Lp.coeFn_add (l • flow t u) (m • flow t v),
      Lp.coeFn_smul l (flow t u),Lp.coeFn_smul m (flow t v)] with x h₁ h₂ h₃
    rw [h₁,Pi.add_apply,h₂,h₃]
    rfl
  filter_upwards [U_slice t (l • u + m • v),U_slice t u,U_slice t v,
    coord_volume.quasiMeasurePreserving.ae he] with x h₁ h₂ h₃ h₄
  exact h₁.trans (h₄.trans (by rw [h₂,h₃]))

theorem packet_extension {a : ℝ} (ha : 0 < a) (b : ℝ) (p q : R3) {γ : ℂ} (hγ : ‖γ‖ = 1)
    {f : H} (hf : f ∈ Submodule.span ℂ (Set.range (fun r : R3 => wave ha b p r γ))) :
    ∃ L : Lens.Space → ℂ → ℂ,
      Measurable (fun z : ℝ × Lens.Space => L z.2 (diskPoint z.1)) ∧
      (∀ x, Differentiable ℂ (L x)) ∧ (∀ x z, L (-x) z = L x (-z)) ∧
      (∀ x, L x 0 = ⟪wave ha b p q γ,f⟫_ℂ) ∧
      ∀ θ ∈ window, ∀ᵐ x ∂(volume : Measure Lens.Space),
        U f (back a b θ,x) = U (wave ha b p q γ) (back a b θ,x) *
          L (loc a b p q θ x) (diskPoint θ) := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨r,rfl⟩ := hf
    refine ⟨packetRatio (r-q),?_,?_,?_,?_,fun _ hθ => packet_factor ha b p q γ r hθ⟩
    · have hd : Measurable diskPoint :=
        (continuous_circleMap 0 1).measurable.comp measurable_id.neg
      have hx := coord_volume.measurable
      unfold packetRatio
      fun_prop
    · intro x
      unfold packetRatio
      fun_prop
    · intro x z
      rw [packetRatio,packetRatio,show coord (-x) = -coord x from rfl,inner_neg_left,
        Complex.ofReal_neg,neg_sq,neg_mul,mul_neg]
    · intro x
      rw [wave_inner ha b p q r hγ]
      simp [packetRatio]
  | zero =>
    refine ⟨fun _ _ => 0,measurable_const,fun _ => differentiable_const _,fun _ _ => rfl,
      fun x => (inner_zero_right _).symm,?_⟩
    intro θ _
    simpa only [zero_smul,add_zero,zero_mul,mul_zero] using
      slice_linear (back a b θ) (0:H) (0:H) 0 0
  | add u v _ _ hu hv =>
    obtain ⟨L,hL,hLd,hLp,hLz,hLu⟩ := hu
    obtain ⟨M,hM,hMd,hMp,hMz,hMv⟩ := hv
    refine ⟨fun x z => L x z + M x z,hL.add hM,fun x => (hLd x).add (hMd x),
      fun x z => by simp only [hLp,hMp],fun x => by simp only [hLz,hMz,inner_add_right],?_⟩
    intro θ hθ
    have hs := slice_linear (back a b θ) u v 1 1
    simp only [one_smul,one_mul] at hs
    filter_upwards [hs,hLu θ hθ,hMv θ hθ] with x hx hy hz
    rw [hx,hy,hz,mul_add]
  | smul c u _ hu =>
    obtain ⟨L,hL,hLd,hLp,hLz,hLu⟩ := hu
    refine ⟨fun x z => c * L x z,measurable_const.mul hL,fun x => (hLd x).const_mul _,
      fun x z => by simp only [hLp],fun x => by simp only [hLz,inner_smul_right],?_⟩
    intro θ hθ
    have hs := slice_linear (back a b θ) u u c 0
    simp only [zero_smul,zero_mul,add_zero] at hs
    filter_upwards [hs,hLu θ hθ] with x hx hy
    rw [hx,hy,mul_left_comm]

end Strichartz.Free.Gauss
