module

public import Strichartz.PacketFrame
import all Strichartz.PacketFrame
public import Strichartz.PacketColumnMass
import all Strichartz.PacketColumnMass
public import Strichartz.PacketWaveNormal
import all Strichartz.PacketWaveNormal

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # The distinguished column in translation coordinates
The mass in degree three, order one plus twice the mass in the radial
degree four component is at most 3/5, before normalizing the residual.
-/
noncomputable section
open MeasureTheory Real Finset
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Gauss.Frame

theorem packet_column {a : ℝ} (ha : 0 < a) (b : ℝ) (p q : R3) {γ : ℂ}
    (hγ : ‖γ‖ = 1) (S : Finset R3) (d : R3 → ℂ)
    (ht : TangentZero (wave ha b p q γ) (packetSum ha b p q γ S d))
    (hc : Curvature (wave ha b p q γ) (packetSum ha b p q γ S d)) :
    columnMass S d ≤ 3/5 := by
  have h := wave_normal ha b p q hγ
  have h₀ : Normal (pair (wave ha b p q γ) (wave ha b p q γ)) (field a b q) 1 (coeff b) 0 :=
    by simpa using h 0
  have hcol := frame_column_normal (wave_gaussian ha b p q hγ) hc a b q h₀
  obtain ⟨hz,hl,hr⟩ := packet_cancel_conj ha b p q hγ S d ht
  refine column_mass_bound S d b _ _ hcol ?_ ?_
  · intro u
    unfold packetSum
    rw [integral_sum_pair S d (fun r => wave ha b p (q+r) γ) _ _
      (fun r => (h r).cross_integrable u)]
    simp_rw [fun r => (h r).cross u]
    exact sum_cross S d (coeff b) u (hl u)
  · unfold packetSum
    rw [integral_sum_pair S d (fun r => wave ha b p (q+r) γ) _ _
      (fun r => (h r).radial_integrable)]
    simp_rw [fun r => (h r).radial]
    exact sum_radial S d (coeff b) hz hr

end Strichartz.Free.Gauss.Frame
