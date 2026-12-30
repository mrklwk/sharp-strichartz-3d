module

public import Strichartz.SharpGaussKernel
import all Strichartz.SharpGaussKernel
public import Strichartz.SharpGaussMatched
import all Strichartz.SharpGaussMatched
public import Strichartz.SharpGaussSpectrumBound
import all Strichartz.SharpGaussSpectrumBound
public import Strichartz.SharpGaussColumn
import all Strichartz.SharpGaussColumn

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # The remaining moment problem on explicit finite sums -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace
namespace Strichartz.Free.Gauss
open Lens

def KernelBound (S : Finset R3) (d : R3 → ℂ) : Prop :=
  let m := kernelGram S d
  kernelSecond S d ≤ 4656/10000*m*constant ∧
  9/8*√m*kernelSecond S d + 172/1000*|kernelThird S d| ≤
    √m*(4459/10000*m + 86/1000*(3/5))*constant

def KernelTests : Prop :=
  ∀ {a : ℝ} (ha : 0 < a) (b : ℝ) (p q : R3) (γ : ℂ), ‖γ‖ = 1 →
    ∀ (S : Finset R3) (d : R3 → ℂ),
      let g := wave ha b p q γ
      let v := packetSum ha b p q γ S d
      TangentZero g v → Curvature g v → KernelBound S d

theorem kernel_equiv {a : ℝ} (ha : 0 < a) (b : ℝ) (p q : R3) {γ : ℂ} (hγ : ‖γ‖ = 1)
    (S : Finset R3) (d : R3 → ℂ) :
    Bounds (wave ha b p q γ) (packetSum ha b p q γ S d) ↔ KernelBound S d := by
  unfold Bounds quad tri KernelBound
  dsimp only
  rw [← packetSum_norm ha b p q hγ S d,Real.sqrt_sq (norm_nonneg _),
    packetSum_second ha b p q hγ S d,packetSum_third ha b p q hγ S d]

theorem kernel_tests_iff : KernelTests ↔ PacketTests := by
  constructor
  · intro h g v hm ht hc
    obtain ⟨a,b,p,q,γ,ha,hγ,rfl,hv⟩ := hm
    obtain ⟨S,d,rfl⟩ := exists_packetSum ha b p q hv
    exact (kernel_equiv ha b p q hγ S d).mpr (h ha b p q γ hγ S d ht hc)
  · intro h a ha b p q γ hγ S d
    refine fun ht hc => (kernel_equiv ha b p q hγ S d).mp (h _ _ ?_ ht hc)
    refine ⟨a,b,p,q,γ,ha,hγ,rfl,?_⟩
    unfold packetSum
    exact Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_range_self (q+r)))

end Strichartz.Free.Gauss
