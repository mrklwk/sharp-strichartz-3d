module

public import Strichartz.SignPlaneYoung
import all Strichartz.SignPlaneYoung
public import Strichartz.SignPlaneSum
import all Strichartz.SignPlaneSum
public import Strichartz.LineFockReduction
import all Strichartz.LineFockReduction

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! From the oscillator identities to the signed estimate with the actual
free evolution and the physical Fock vacuum projection. -/
noncomputable section
open MeasureTheory Real
namespace Strichartz.Free.Gauss
open Lens Variational SmoothMax
namespace Signed
open Projection.Schur

def test (F : H) (p : PlaneH) (v : LineH) (c : ℝ) (z : Domain) :=
  c • Free.U F z - (Projection.A*c^2) • Free.U (separatedInput p v) z

def Oscillator (F : H) (p : PlaneH) (v : LineH) (c D : ℝ) :=
  ∃ r : Domain → ℝ, (∀ z, 0 < r z) ∧
    Integrable (M r (Free.U (separatedInput p v)) (test F p v c)) ∧
    Integrable (B r (test F p v c)) ∧
    Nonempty (Expansion
      (∫ z, M r (Free.U (separatedInput p v)) (test F p v c) z)
      (∫ z, B r (test F p v c) z)
      ((1-Projection.A*c^2)^2+(c^2-1)) ((1-Projection.A*c^2)^2)
      ((1-Projection.A*c^2)^2 * D) v)

theorem of_oscillator {F : H} {p : PlaneH} {v : LineH} {c D : ℝ}
    (hv : ‖v‖ = 1) (hc : 1 ≤ c) (hD : D ≤ 468/1000)
    (ho : Oscillator F p v c D) : SignedPlane F p v c := by
  obtain ⟨r,hr,hm,hb,⟨e⟩⟩ := ho
  unfold SignedPlane square
  refine (young hr hm hb).trans ?_
  have h₁ := e.bound hv
  have h₂ : R * ((1-Projection.A*c^2)^2+(c^2-1)) +
      (Q-R)*(1-Projection.A*c^2)^2 + (m+s-Q)*((1-Projection.A*c^2)^2 * D) ≤
      Projection.coeff (468/1000)*(1-Projection.A*c^2)^2 + 511/1000*(c^2-1) := by
    unfold Projection.coeff R Q m s
    linarith only [mul_le_mul_of_nonneg_left hD (sq_nonneg (1-Projection.A*c^2))]
  refine (mul_le_mul_of_nonneg_left (h₁.trans h₂) constant_pos.le).trans ?_
  rw [mul_comm constant]
  refine mul_le_mul_of_nonneg_left gaussian_le_value ?_
  have ht : 0 ≤ c^2-1 := by nlinarith only [hc]
  unfold Projection.coeff
  have hu : 0 ≤ 1-(468/1000:ℝ) := by norm_num
  positivity

end Signed

/-- Expansion in oscillator modes for the signed test. -/
def SignedIdentities :=
  ∀ (n : ℕ) (F : H) (a : ℂ) (p : PlaneH) (v : LineH) (c : ℝ), LateMaximum n F →
    ∀ hc : PlaneComponent F a p v c, BestPlane F p v → SmallLine a v →
      Signed.Oscillator F p v c (‖Line.Fock.vacuum hc.plane.2.1 v‖^2)

theorem signed_of_identities (hl : Line.Fock.Regularity) (ho : SignedIdentities) :
    SignedEstimate := by
  intro n F a p v c h hc hb hv
  obtain ⟨ρ,hg⟩ := hl a v hc.plane.2.1 hc.line hv
  apply Signed.of_oscillator hc.line hc.lower _ (ho n F a p v c h hc hb hv)
  rw [Line.Fock.ground]
  exact (Projection.Model.fock_bound (Line.Fock.entire hc.plane.2.1 v)
    (fun z => (Line.Fock.small hc.plane.2.1 hv z).le)
    (Line.Fock.unit_mass hc.plane.2.1 hc.line) hg).le

end Strichartz.Free.Gauss
