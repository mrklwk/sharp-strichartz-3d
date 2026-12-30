module

public import Strichartz.PacketFlow
import all Strichartz.PacketFlow
public import Strichartz.LocalVersion
import all Strichartz.LocalVersion

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-!
# The transformed spacetime solution
The spatial center is affine in time. The statement at fixed t concerns
spatial almost-everywhere equality for the jointly measurable versions.
-/
noncomputable section
open MeasureTheory Real
namespace Strichartz.Free
open Lens

theorem coord_affine (a : ℝ) (x : Lens.Space) (q : R3) :
    coord (a • x + plain q) = a • coord x + q := rfl

variable {a : ℝ} {c : ℂ}

theorem move_norm (ha : 0 < a) (p q : R3) (hc : ‖c‖ = 1) (v : R3 → ℂ) (x : R3) :
    ‖move a p q c v x‖ = a^(3/2:ℝ) * ‖v (a • x + q)‖ := by
  rw [move,norm_mul,norm_mul,norm_mul,carrier_norm,hc,one_mul,mul_one,
    Complex.norm_real,Real.norm_of_nonneg (by positivity)]

theorem wave_spacetime (ha : 0 < a) (t b : ℝ) (p q : R3) (hc : ‖c‖ = 1) :
    ∀ᵐ x ∂volume, ‖U (wave ha b p q c) (t,x)‖ =
      a^(3/2:ℝ) * ‖U gaussian (a^2*t+b,a • x + plain (drift a t p q))‖ := by
  letI := Lens.haar
  have h₁ := (measurePreserving_add_right volume (plain (drift a t p q))).quasiMeasurePreserving.ae
    (U_slice (a^2*t+b) gaussian)
  have h₂ := (Measure.quasiMeasurePreserving_smul volume ha.ne').ae h₁
  have h₃ := coord_volume.quasiMeasurePreserving.ae
    (wave_ae ha (a^2*t+b) p (drift a t p q) (phase t p*c))
  have h₄ : ‖phase t p*c‖ = 1 := by rw [norm_mul,unit_phase,hc,one_mul]
  filter_upwards [U_slice t (wave ha b p q c),h₂,h₃] with x hu hv hw
  rw [hu,flow_wave,hw,move_norm ha _ _ h₄,hv,coord_affine]

theorem Gaussian.orbit {f : H} (hf : Gaussian f) : Lens.Orbit (U f) (U gaussian) := by
  obtain ⟨a,b,p,q,c,ha,hc,he⟩ := hf
  have h : f = wave ha b p q c := Lp.ext (he.trans (wave_ae ha b p q c).symm)
  rw [h]
  exact ⟨a,b,fun t => plain (drift a t p q),ha,
    Filter.Eventually.of_forall fun t => wave_spacetime ha t b p q hc⟩

end Strichartz.Free
