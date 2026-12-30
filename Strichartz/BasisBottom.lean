module

public import Strichartz.SignPlaneReduction
import all Strichartz.SignPlaneReduction

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Continuity of the difference-coordinate ground energy in both inputs. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace Strichartz.Free.Gauss.Signed
open ProductL2

def bottomEnergy {a : ℂ} (ha : 0 < a.re) (p : PlaneH) (v : LineH) (G : H) :=
  ‖Row.B (Line.Fock.beam (tensor (project p G) v)) (Line.Fock.unitPacket ha 0)‖^2

theorem bottom_continuous {a : ℂ} (ha : 0 < a.re) (p : PlaneH) :
    Continuous (fun x : LineH × H => bottomEnergy ha p x.1 x.2) := by
  have hp : Continuous (fun x : LineH × H => (project p x.2,x.1)) :=
    ((embed p).adjoint.continuous.comp continuous_snd).prodMk continuous_fst
  have ht := (continuous_tensor (volume : Measure ℝ) (volume : Measure ℝ)).comp hp
  have hb := Line.Fock.beam.continuous.comp ht
  exact ((Row.col (Line.Fock.unitPacket ha 0)).adjoint.continuous.comp hb).norm.pow 2

theorem bottom_limit {a : ℂ} (ha : 0 < a.re) (p : PlaneH)
    {v : LineH} {G : H} {w : ℕ → LineH} {W : ℕ → H}
    (hv : Tendsto w atTop (𝓝 v)) (hG : Tendsto W atTop (𝓝 G)) :
    Tendsto (fun n => bottomEnergy ha p (w n) (W n)) atTop (𝓝 (bottomEnergy ha p v G)) := by
  have hh := ((bottom_continuous ha p).tendsto (v,G)).comp (hv.prodMk_nhds hG)
  simp only [Function.comp_def] at hh
  exact hh

theorem product_limit (p : PlaneH) {v : LineH} {w : ℕ → LineH}
    (hv : Tendsto w atTop (𝓝 v)) :
    Tendsto (fun n => separatedInput p (w n)) atTop (𝓝 (separatedInput p v)) := by
  have hh := ((embed p).continuous.tendsto v).comp hv
  exact hh

end Strichartz.Free.Gauss.Signed
