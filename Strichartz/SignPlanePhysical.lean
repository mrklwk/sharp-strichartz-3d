module

public import Strichartz.SignPlaneModes
import all Strichartz.SignPlaneModes
public import Strichartz.LinearVersion
import all Strichartz.LinearVersion

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! A formulation of the remaining oscillator calculation independent of
the variational problem. The input is arbitrary and the right sides are
ordinary radial integrals, not matrix comparisons. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Strichartz.Free.Gauss.Signed
open Projection.Schur ProductL2
variable {F : H} {p : PlaneH} {v : LineH} {a : ℂ} {c : ℝ}

theorem test_ae (F : H) (p : PlaneH) (v : LineH) (c : ℝ) :
    Free.U (input F p v c) =ᵐ[volume] test F p v c := by
  have h := linear_U c (-(Projection.A*c^2)) F (separatedInput p v)
  rw [neg_smul,← sub_eq_add_neg] at h
  filter_upwards [h] with z hz
  rw [input,hz,test]
  simp [Complex.real_smul,sub_eq_add_neg]

/-- The continuum identities in physical coordinates. The beam is the
orthogonal sum and difference change of variables. The zeroth coefficient
uses the normalized Gaussian in the difference coordinate. -/
structure Decomposition (e : Frame p v) (ha : 0 < a.re) (r : Domain → ℝ) (G : H) where
  ι : Type
  block : ι → Block
  intM : Integrable (M r (Free.U (separatedInput p v)) (Free.U G))
  intB : Integrable (B r (Free.U G))
  diagonal : HasSum (fun d => Planar.diagonal d.2.1 d.1 * ‖project (e.mode d) G‖^2)
    (∫ z, B r (Free.U G) z)
  weighted : HasSum (fun i => ∫ x, ‖Planar.radial (block i) x‖^2 ∂Planar.law)
    (∫ z, M r (Free.U (separatedInput p v)) (Free.U G) z)
  base : HasSum (fun i => (block i).zero)
    (‖Row.B (Line.Fock.beam (tensor (project p G) v)) (Line.Fock.unitPacket ha 0)‖^2)
  difference : ∀ d, HasSum (fun i => (block i).slot d)
    (‖evenPart (project (e.mode d) G) v‖^2)

theorem of_decomposition (hc : PlaneComponent F a p v c) (hf : ‖F‖ = 1)
    (hb : BestPlane F p v) {r : Domain → ℝ} (hr : ∀ z, 0 < r z)
    {e : Frame p v} (d : Decomposition e hc.plane.2.1 r (input F p v c)) :
    Oscillator F p v c (‖Line.Fock.vacuum hc.plane.2.1 v‖^2) := by
  have hM : M r (Free.U (separatedInput p v)) (Free.U (input F p v c)) =ᵐ[volume]
      M r (Free.U (separatedInput p v)) (test F p v c) := by
    filter_upwards [test_ae F p v c] with z hz
    rw [M,M,hz]
  have hB : B r (Free.U (input F p v c)) =ᵐ[volume] B r (test F p v c) := by
    filter_upwards [test_ae F p v c] with z hz
    rw [B,B,hz]
  refine ⟨r,hr,d.intM.congr hM,d.intB.congr hB,⟨{
    ι := d.ι
    block := d.block
    u := fun i => project (e.mode i) (input F p v c)
    total := by rw [← mass hc hf]; exact e.tight _
    planar := e.head_sum hc
    diagonal := ?_
    weighted := ?_
    base := ?_
    tangent := ?_
    difference := d.difference
  }⟩⟩
  · rw [← integral_congr_ae hB]
    simpa only [Planar.diagonal_eq] using d.diagonal
  · rw [← integral_congr_ae hM]
    simpa only [Planar.radial_form] using d.weighted
  · rw [← difference_vacuum hc hc.plane.2.1]
    exact d.base
  · intro i hi
    obtain ⟨h₁,h₂,h₃⟩ := e.tangent i hi
    exact project_tangent hc hb h₁ h₂ h₃

end Strichartz.Free.Gauss.Signed
namespace Strichartz.Free.Gauss

def OscillatorIdentities :=
  ∀ (a : ℂ) (p : PlaneH) (v : LineH), ∀ hp : Width a p, ‖v‖ = 1 →
    ∃ (r : Domain → ℝ) (e : Signed.Frame p v), (∀ z, 0 < r z) ∧
      ∀ G : H, Nonempty (Signed.Decomposition e hp.2.1 r G)

theorem signed_identities_of_oscillator (h : OscillatorIdentities) : SignedIdentities := by
  intro n F a p v c hm hc hb _
  obtain ⟨r,e,hr,hd⟩ := h a p v hc.plane hc.line
  exact Signed.of_decomposition hc hm.1.1 hb hr (hd _).some

theorem signed_of_oscillator (hl : Line.Fock.Regularity) (h : OscillatorIdentities) :
    SignedEstimate :=
  signed_of_identities hl (signed_identities_of_oscillator h)

end Strichartz.Free.Gauss
