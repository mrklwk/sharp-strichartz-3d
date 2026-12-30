module

public import Strichartz.TripleLine
import all Strichartz.TripleLine
public import Strichartz.TripleTensor
import all Strichartz.TripleTensor

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Summation of the three-coordinate inequality for the actual leading
line factor. The projection representation remains an explicit hypothesis. -/
noncomputable section
open Finset Filter
open scoped Topology
namespace Strichartz.TripleBlock

theorem tensor_limit (f : ℕ → ℂ) (h₁ : f 1 = 0) (h₂ : f 2 = 0)
    {u V : ℝ} (hu : HasSum (fun j : ℕ => ((j+1).factorial:ℝ)*‖f (j+1)‖^2) u)
    (q : ∀ n, Col n → ℂ) (hq : HasSum (defect f q) V) :
    ∃ z : ℝ, 0 ≤ z ∧ z ≤ (2/5-2/9)*u ∧
      3*(‖f 0‖^2)^2*(2/5*u-z)+3*(33/2)*‖f 0‖^2*z^2 ≤ V := by
  obtain ⟨z,hz,hx,ht⟩ := tail_limit f hu
  refine ⟨z,hz,hx,?_⟩
  have hu' : Tendsto (fun n => tailU n f) atTop (𝓝 u) := hu.tendsto_sum_nat
  refine le_of_tendsto ((((hu'.const_mul (2/5)).sub ht).const_mul (3*(‖f 0‖^2)^2)).add
    ((ht.pow 2).const_mul (3*(33/2)*‖f 0‖^2))) (Eventually.of_forall fun N => ?_)
  have hh := hq.summable.sum_le_tsum (range (3*N+1)) (fun i _ => defect_nonneg f q i)
  rw [hq.tsum_eq] at hh
  simpa only [show (3:ℝ)*(33/2)=99/2 by norm_num] using (tensor_gap N f h₁ h₂ q).trans hh

end Strichartz.TripleBlock

namespace Strichartz.Free.Decomposition
open Gauss Gauss.Line.Fock TripleBlock
variable {F : H} {ι : Type} (d : Decomposition F ι) {a : ℂ} {p : LineH}
local notation "o₁" => (Sum.inl () : Unit ⊕ ι)

def TripleRepresentation (hp : d.BestLine a p) : Prop :=
  ∀ c : ℂ, ∃ q : ∀ n, Col n → ℂ,
    HasSum (defect (lineCoeff (Basis.shifted hp.1.2.1 c) (d.v o₁)) q) d.gap₆

theorem triple_of_representation (hp : d.BestLine a p) (hr : d.TripleRepresentation hp) :
    d.TripleBound p := by
  obtain ⟨c,h₁,h₂,hm,hu⟩ := d.line_coeff hp
  obtain ⟨q,hq⟩ := hr c
  obtain ⟨z,_,hz,hv⟩ := tensor_limit _ h₁ h₂ hu q hq
  rw [hm] at hv
  exact ⟨z,hz,hv⟩

end Strichartz.Free.Decomposition
