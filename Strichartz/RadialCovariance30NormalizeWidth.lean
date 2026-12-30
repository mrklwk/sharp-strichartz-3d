module

public import Strichartz.RadialCovariance30Normalize
import all Strichartz.RadialCovariance30Normalize

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Every inverse common normalization preserves the complete Gaussian
families; nearest-Gaussian comparisons may therefore be transported. -/
noncomputable section
namespace Strichartz.Free.RadialCovariance
open Gauss

theorem orient_plane_symm_width {a : ℂ} {f : PlaneH} (hf : Width a f) (flip : Bool) :
    ∃ b : ℂ, Width b ((orientSymmetry flip).symm f) := by
  cases flip
  · exact ⟨a,hf⟩
  · have h := width_chirp_symm
      (width_plane_flow (width_chirp_symm hf (-1)) (-(1/2))) (-1)
    exact ⟨_,h⟩

theorem orient_line_symm_width {a : ℂ} {f : LineH} (hf : Width a f) (flip : Bool) :
    ∃ b : ℂ, Width b ((orientSymmetry flip).symm f) := by
  cases flip
  · exact ⟨a,hf⟩
  · have h := width_chirp_symm
      (width_line_flow (width_chirp_symm hf (-1)) (-(1/2))) (-1)
    exact ⟨_,h⟩

theorem normalizer_plane_symm_width {a : ℂ} {f : PlaneH} (hf : Width a f)
    (κ τ : ℝ) (flip : Bool) :
    ∃ b : ℂ, Width b ((normalizer κ τ flip).symm f) := by
  obtain ⟨b,hb⟩ := orient_plane_symm_width hf flip
  exact ⟨_,width_chirp_symm (width_plane_flow hb (-τ)) κ⟩

theorem normalizer_line_symm_width {a : ℂ} {f : LineH} (hf : Width a f)
    (κ τ : ℝ) (flip : Bool) :
    ∃ b : ℂ, Width b ((normalizer κ τ flip).symm f) := by
  obtain ⟨b,hb⟩ := orient_line_symm_width hf flip
  exact ⟨_,width_chirp_symm (width_line_flow hb (-τ)) κ⟩

end Strichartz.Free.RadialCovariance
