module

public import Strichartz.SignPlaneBeam
import all Strichartz.SignPlaneBeam

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Reduction of the signed estimate to the two physical oscillator
identities. Both use the same modes for every test function G. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Strichartz.Free.Gauss
open Projection.Schur

/-- What remains of the oscillator calculation. After changing coordinates
with scale r, the two weighted integrals split into radial pieces. -/
def RadialIdentities :=
  ∀ (a : ℂ) (p : PlaneH) (v : LineH), ∀ hp : Width a p, ‖v‖ = 1 →
    ∃ (r : Domain → ℝ) (e : Signed.Frame p v) (h : Signed.Hermites hp.2.1),
      (∀ z, 0 < r z) ∧ ∀ G : H,
        Integrable (M r (Free.U (separatedInput p v)) (Free.U G)) ∧
        Integrable (B r (Free.U G)) ∧
        HasSum (fun d => Planar.diagonal d.2.1 d.1 * ‖Signed.project (e.mode d) G‖^2)
          (∫ z, B r (Free.U G) z) ∧
        HasSum (fun i => ∫ x, ‖Planar.radial (h.block e G i) x‖^2 ∂Planar.law)
          (∫ z, M r (Free.U (separatedInput p v)) (Free.U G) z)

theorem oscillator_of_radial (h : RadialIdentities) : OscillatorIdentities := by
  intro a p v hp hv
  obtain ⟨r,e,b,hr,hd⟩ := h a p v hp hv
  refine ⟨r,e,hr,fun G => ?_⟩
  obtain ⟨hm,hb,ha,hw⟩ := hd G
  exact ⟨{
    ι := Signed.Hermites.Index
    block := b.block e G
    intM := hm
    intB := hb
    diagonal := ha
    weighted := hw
    base := b.base e G
    difference := b.difference e G
  }⟩

theorem signed_identities_of_radial (h : RadialIdentities) : SignedIdentities :=
  signed_identities_of_oscillator (oscillator_of_radial h)

theorem signed_of_radial (hl : Line.Fock.Regularity) (h : RadialIdentities) :
    SignedEstimate :=
  signed_of_identities hl (signed_identities_of_radial h)

end Strichartz.Free.Gauss
