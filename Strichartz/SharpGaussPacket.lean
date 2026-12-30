module

public import Strichartz.Packet
import all Strichartz.Packet
public import Strichartz.SmoothEuclidean
import all Strichartz.SmoothEuclidean

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Free evolution of a member of the normalized Gaussian family -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace
namespace Strichartz.Free
open Lens Variational

theorem Gaussian.value_eq {g : H} (hg : Gaussian g) : J g = constant := hg.equality

theorem Gaussian.nonzero_ae {g : H} (hg : Gaussian g) : ∀ᵐ z ∂volume, U g z ≠ 0 := by
  obtain ⟨a,b,q,ha,h⟩ := hg.orbit
  haveI := Lens.haar
  rw [Measure.volume_eq_prod]
  apply (Measure.ae_prod_iff_ae_ae ((measurable_U g) (measurableSet_singleton (0:ℂ))).compl).2
  filter_upwards [h] with t ht
  have he := (measurePreserving_add_right volume (q t)).quasiMeasurePreserving.ae
    (gaussian_profile.formula (a^2*t+b))
  filter_upwards [ht,(Measure.quasiMeasurePreserving_smul volume ha.ne').ae he] with x hx hx'
  change U g (t,x) ≠ 0
  apply norm_pos_iff.mp
  rw [hx,hx']
  positivity

theorem Gaussian.value_le {g : H} (hg : Gaussian g) :
    J g ≤ SmoothMax.value J := law.le_value hg.unit

end Strichartz.Free
