module

public import Strichartz.TTData
import all Strichartz.TTData
public import Strichartz.Signed
import all Strichartz.Signed

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # The free space-time representative and the finite norm assertion -/
noncomputable section
open MeasureTheory
namespace Strichartz.Free
open Lens

def U (f : H) (z : ℝ × Lens.Space) := rep f (z.1,coord z.2)

theorem measurable_U (f : H) : Measurable (U f) :=
  (Strichartz.Space.spacetimeVersion (continuous_flow f)).choose_spec.1.comp
    (measurable_fst.prodMk (coord_volume.measurable.comp measurable_snd))

theorem U_slice (t : ℝ) (f : H) :
    (fun x => U f (t,x)) =ᵐ[volume] fun x => flow t f (coord x) :=
  coord_volume.quasiMeasurePreserving.ae
    ((Strichartz.Space.spacetimeVersion (continuous_flow f)).choose_spec.2 t)

def Nonsharp : Prop :=
  ∃ C : ℝ, ∀ f : H, Integrable (fun z => density (U f z)) ∧
    mass volume (U f) ≤ C * ‖f‖^(10/3:ℝ)

end Strichartz.Free
