module

public import Strichartz.SharpGaussModel
import all Strichartz.SharpGaussModel

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Extension of the quadratic estimate to the entire tangent complement

The finite-statistics slice preserves the zeroth and first variations.
The quadratic estimate needs no hypothesis about the second variation.
-/
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace Strichartz.Free.Gauss

theorem tangent_matched_approx {g v : H} (hg : Gaussian g) (ht : TangentZero g v) :
    ∃ u : ℕ → H, Tendsto u atTop (𝓝 v) ∧ ∀ n, Matched g (u n) ∧ TangentZero g (u n) := by
  obtain ⟨F,i₁,i₂,i₃,A,hA⟩ := finite_statistics hg
  obtain ⟨a,b,p,q,γ,ha,hγ,he⟩ := hg
  have hw : g = wave ha b p q γ := Lp.ext (he.trans (wave_ae ha b p q γ).symm)
  let S := Submodule.span ℂ (Set.range (fun r => wave ha b p r γ))
  have hd : Dense (S : Set H) := by
    intro x
    change x ∈ S.topologicalClosure
    rw [show S.topologicalClosure = ⊤ from wave_dense ha b p hγ]
    exact Submodule.mem_top
  obtain ⟨u,hu,hs⟩ := dense_slice S hd A v
  refine ⟨u,hu,fun n => ⟨⟨a,b,p,q,γ,ha,hγ,hw,(hs n).1⟩,?_,?_⟩⟩
  · exact (hA _ _ (hs n).2 0 0 0 0 (by decide)).trans ht.1
  · intro d L
    exact (hA _ _ (hs n).2 _ _ _ 1 (by decide)).trans (ht.2 d L)

theorem quadratic_limit
    (h : ∀ {a : ℝ} (ha : 0 < a) (b : ℝ) (p q : R3) (γ : ℂ), ‖γ‖ = 1 →
      ∀ (S : Finset R3) (d : R3 → ℂ),
        TangentZero (wave ha b p q γ) (packetSum ha b p q γ S d) →
        kernelSecond S d ≤ 4656/10000*kernelGram S d*Lens.constant)
    {g v : H} (hg : Gaussian g) (ht : TangentZero g v) :
    quad g v ≤ 4656/10000*‖v‖^2*Lens.constant := by
  have hf {g u : H} (hm : Matched g u) (ht' : TangentZero g u) :
      quad g u ≤ 4656/10000*‖u‖^2*Lens.constant := by
    obtain ⟨a,b,p,q,γ,ha,hγ,rfl,hu⟩ := hm
    obtain ⟨S,d,rfl⟩ := exists_packetSum ha b p q hu
    rw [quad, packetSum_second ha b p q hγ S d, packetSum_norm ha b p q hγ S d]
    exact h ha b p q γ hγ S d ht'
  have hc : IsClosed {u : H | quad g u ≤ 4656/10000*‖u‖^2*Lens.constant} :=
    isClosed_le (continuous_quad g) (by fun_prop)
  obtain ⟨u,hu,hs⟩ := tangent_matched_approx hg ht
  exact hc.mem_of_tendsto hu (.of_forall fun n => hf (hs n).1 (hs n).2)

end Strichartz.Free.Gauss
