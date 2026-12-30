module

public import Strichartz.SharpGaussPureFinite
import all Strichartz.SharpGaussPureFinite
public import Strichartz.SharpGaussContinuous
import all Strichartz.SharpGaussContinuous
public import Strichartz.SharpGaussDense
import all Strichartz.SharpGaussDense

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # The pure holomorphic moments vanish through degree three

The weighted power identity extends by continuity from the dense span
of translates of the reference packet. The normalized overlap then
annihilates the constant coefficient.
-/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Gauss
open Lens

theorem purePower_eq {g : H} (hg : Gaussian g) (f : H) (c : ℝ) {k : ℕ} (hk : k ≤ 3) :
    purePower f g c k = constant * (((c:ℂ)*⟪g,f⟫_ℂ - 1)^k).re := by
  obtain ⟨a,b,p,q,γ,ha,hγ,hu⟩ := hg
  have hge : g = wave ha b p q γ := Lp.ext (hu.trans (wave_ae ha b p q γ).symm)
  let S := Submodule.span ℂ (Set.range (fun r : R3 => wave ha b p r γ))
  have hcl : f ∈ closure (S : Set H) := by
    change f ∈ S.topologicalClosure
    rw [show S.topologicalClosure = ⊤ from wave_dense ha b p hγ]
    exact Submodule.mem_top
  have hcont : Continuous (fun u : H => constant * (((c:ℂ)*⟪g,u⟫_ℂ - 1)^k).re) := by
    fun_prop
  refine closure_minimal ?_ (isClosed_eq (continuous_purePower g c hk) hcont) hcl
  intro u hu
  change purePower u g c k = constant * (((c:ℂ)*⟪g,u⟫_ℂ - 1)^k).re
  rw [hge]
  exact pure_span ha b p q hγ hu c hk

theorem purePower_vanish {f g : H} {c : ℝ} (hg : Gaussian g)
    (hip : (c:ℂ)*⟪f,g⟫_ℂ = 1) (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ 3) :
    purePower f g c k = 0 := by
  have he : (c:ℂ)*⟪g,f⟫_ℂ = 1 := by
    simpa only [map_mul,Complex.conj_ofReal,inner_conj_symm,map_one] using congrArg (starRingEnd ℂ) hip
  rw [purePower_eq hg f c hk',he,sub_self,zero_pow (by omega : k ≠ 0),Complex.zero_re,mul_zero]

end Strichartz.Free.Gauss
