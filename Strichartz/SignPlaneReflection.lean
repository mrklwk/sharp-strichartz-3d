module

public import Strichartz.SignPlaneParity
import all Strichartz.SignPlaneParity

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Reflection of the difference coordinate interchanges the two physical
inputs. Consequently the usual one-variable parity law suffices. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Strichartz.Free.Gauss.Signed
open Projection.Schur ProductL2 Line.Fock

def flipLine (x : ℝ × ℝ) := (x.1,-x.2)

theorem flip_mp : MeasurePreserving flipLine pairs pairs :=
  (MeasurePreserving.id (volume : Measure ℝ)).prod (Measure.measurePreserving_neg volume)

def flipMap : Row.K →ₗᵢ[ℂ] Row.K := Lp.compMeasurePreservingₗᵢ ℂ _ flip_mp

theorem flip_ae (q : Row.K) : ∀ᵐ x ∂pairs, flipMap q x = q (flipLine x) :=
  Lp.coeFn_compMeasurePreserving q flip_mp

theorem flip_beam (u v : LineH) :
    flipMap (beam (tensor u v)) = beam (tensor v u) := by
  apply Lp.ext
  filter_upwards [flip_ae (beam (tensor u v)),
    flip_mp.quasiMeasurePreserving.ae (beam_ae (tensor u v)),
    (preserves.comp flip_mp).quasiMeasurePreserving.ae (tensor_ae u v),
    beam_ae (tensor v u),preserves.quasiMeasurePreserving.ae (tensor_ae v u)]
    with x hx h₁ h₂ h₃ h₄
  simp only [Function.comp_apply] at h₂
  rw [hx,h₁,h₂,h₃,h₄]
  simp [frame,flipLine,sub_eq_add_neg,mul_comm]

theorem flip_parity (u v : LineH) (i : ℕ)
    (hv : ∀ᵐ x : ℝ, v (-x) = (-1:ℂ)^i * v x) :
    flipMap (tensor u v) = (-1:ℂ)^i • tensor u v := by
  apply Lp.ext
  filter_upwards [flip_ae (tensor u v),flip_mp.quasiMeasurePreserving.ae (tensor_ae u v),
    tensor_ae u v,Measure.quasiMeasurePreserving_snd.ae hv,
    Lp.coeFn_smul ((-1:ℂ)^i) (tensor u v)] with x hx h₁ h₂ h₃ h₄
  rw [hx,h₁,h₄,Pi.smul_apply,h₂]
  simp only [flipLine,h₃,smul_eq_mul,mul_left_comm]

theorem parity_swap (u v r w : LineH) (i : ℕ)
    (hw : ∀ᵐ x : ℝ, w (-x) = (-1:ℂ)^i * w x) :
    ⟪beam (tensor v u),tensor r w⟫_ℂ =
      (-1:ℂ)^i * ⟪beam (tensor u v),tensor r w⟫_ℂ := by
  rw [← flipMap.inner_map_map (beam (tensor v u)) (tensor r w),flip_beam,
    flip_parity r w i hw,inner_smul_right]

def hermitesOfParity {a : ℂ} (ha : 0 < a.re) (h : ℕ → LineH)
    (h₀ : h 0 = unitPacket ha 0)
    (h₁ : ∀ w : LineH, HasSum (fun i => ‖⟪w,h i⟫_ℂ‖^2) (‖w‖^2))
    (h₂ : ∀ q : Row.K, HasSum (fun k : ℕ × ℕ =>
      ‖⟪q,tensor (h k.2) (h k.1)⟫_ℂ‖^2) (‖q‖^2))
    (hp : ∀ i : ℕ, ∀ᵐ x : ℝ, h i (-x) = (-1:ℂ)^i * h i x) : Hermites ha :=
  (⟨h,h₀,h₁,h₂,fun u v i j => parity_swap u v (h j) (h i) i (hp i)⟩ : ParityBasis ha).hermites

end Strichartz.Free.Gauss.Signed
