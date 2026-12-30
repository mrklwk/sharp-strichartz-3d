module

public import Strichartz.SharpGaussBounds
import all Strichartz.SharpGaussBounds
public import Strichartz.SharpGaussSlice
import all Strichartz.SharpGaussSlice
public import Strichartz.SharpGaussStatistics
import all Strichartz.SharpGaussStatistics

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # A reduction to finite translates with identical Gaussian parameters

The approximation preserves both the first and second variations exactly.
Only the translation q varies within each span. The number of translates
is unrestricted.
-/
noncomputable section
open MeasureTheory Real Filter
open scoped InnerProductSpace Topology
namespace Strichartz.Free.Gauss

def Matched (g v : H) : Prop :=
  ∃ (a b : ℝ) (p q : R3) (γ : ℂ) (ha : 0 < a), ‖γ‖ = 1 ∧
    g = wave ha b p q γ ∧ v ∈ Submodule.span ℂ (Set.range (fun r => wave ha b p r γ))

theorem Matched.gaussian {g v : H} (hm : Matched g v) : Gaussian g := by
  obtain ⟨a,b,p,q,γ,ha,hγ,rfl,_⟩ := hm
  exact wave_gaussian ha b p q hγ

theorem matched_approx {g y : H} (hg : Gaussian g)
    (ht : TangentZero g y) (hc : Curvature g y) :
    ∃ v : ℕ → H, Tendsto v atTop (𝓝 y) ∧
      ∀ n, Matched g (v n) ∧ TangentZero g (v n) ∧ Curvature g (v n) := by
  obtain ⟨F,i₁,i₂,i₃,A,hA⟩ := finite_statistics hg
  obtain ⟨a,b,p,q,γ,ha,hγ,he⟩ := hg
  have hw : g = wave ha b p q γ := Lp.ext (he.trans (wave_ae ha b p q γ).symm)
  let S := Submodule.span ℂ (Set.range (fun r => wave ha b p r γ))
  have hd : Dense (S : Set H) := by
    intro x
    change x ∈ S.topologicalClosure
    rw [show S.topologicalClosure = ⊤ from wave_dense ha b p hγ]
    exact Submodule.mem_top
  obtain ⟨v,hv,hv'⟩ := dense_slice S hd A y
  refine ⟨v,hv,fun n => ⟨⟨a,b,p,q,γ,ha,hγ,hw,(hv' n).1⟩,?_,?_⟩⟩
  · refine ⟨(hA _ _ (hv' n).2 0 0 0 0 (by decide)).trans ht.1,?_⟩
    intro d L
    exact (hA _ _ (hv' n).2 _ _ _ 1 (by decide)).trans (ht.2 d L)
  · intro α β L
    unfold stat
    rw [hA _ _ (hv' n).2 α β L 2 le_rfl]
    exact hc α β L

def PacketTests : Prop :=
  ∀ g v : H, Matched g v → TangentZero g v → Curvature g v → Bounds g v

theorem PacketTests.extend (h : PacketTests) {g y : H} (hg : Gaussian g)
    (ht : TangentZero g y) (hc : Curvature g y) : Bounds g y := by
  obtain ⟨v,hv,hh⟩ := matched_approx hg ht hc
  exact (closed_bounds g).mem_of_tendsto hv (.of_forall fun n =>
    h g (v n) (hh n).1 (hh n).2.1 (hh n).2.2)

theorem PacketTests.test (h : PacketTests) (f : H) : Test f := by
  intro g c s a _ _
  exact a.mixed (h.extend a.gauss a.orthogonal a.curvature)

theorem PacketTests.finite (h : PacketTests) : FiniteTests := fun f _ => h.test f

end Strichartz.Free.Gauss
