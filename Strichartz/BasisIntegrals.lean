module

public import Strichartz.BasisCutoff
import all Strichartz.BasisCutoff

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The physical calculation still needed for the signed bound.
Only finite sums appear on the spectral side of the two tests. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace Strichartz.Free.Gauss.Signed
open Projection.Schur Line.Fock

namespace Coordinates
variable {a : ℂ} {p : PlaneH} {hp : Width a p} (w : Coordinates hp)

/-- For each cutoff the same two finite sums suffice for both complex
signs. The positive scale may depend on the input. -/
def Integrals :=
  ∀ (N : ℕ) (v : LineH) (G : H), v ∈ lineSpan hp.2.1 N → ‖v‖ = 1 →
    G ∈ w.spaceSpan N → ∃ r : Domain → ℝ, (∀ z, 0 < r z) ∧
      Integrable (M r (Free.U (separatedInput p v)) (Free.U G)) ∧
      Integrable (B r (Free.U G)) ∧
      (∫ z, B r (Free.U G) z) = w.diagonalSum N G ∧
      (∫ z, M r (Free.U (separatedInput p v)) (Free.U G) z) = w.weightedSum N v G

theorem dense_of_integrals (h : w.Integrals) : w.DenseBound := by
  intro v hv hn G hG
  obtain ⟨N,h₁,h₂⟩ := (w.common_cutoff hv hG).exists
  obtain ⟨r,hr,hm,hb,hd,hw⟩ := h N v G h₁ hn h₂
  have hD := w.diagonal_sum h₂
  have hM := w.weighted_sum h₁ h₂
  rw [← hd] at hD
  rw [← hw] at hM
  have he : (w.frame v).mode = w.modes := rfl
  rw [← he] at hD
  refine w.young_bound hn hr {
    ι := Hermites.Index
    block := w.block v G
    intM := hm
    intB := hb
    diagonal := hD
    weighted := hM
    base := (Basis.hermites hp.2.1).base (w.frame v) G
    difference := (Basis.hermites hp.2.1).difference (w.frame v) G
  }

end Coordinates

def FiniteOscillator :=
  ∀ (a : ℂ) (p : PlaneH) (hp : Width a p), (Coordinates.standard hp).Integrals

end Strichartz.Free.Gauss.Signed
