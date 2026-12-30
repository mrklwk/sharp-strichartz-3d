module

public import Strichartz.SixSwap
import all Strichartz.SixSwap
public import Strichartz.SixDegrees
import all Strichartz.SixDegrees

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The contraction recurrence from a triangular swap on the slot
subspace. The equality for the contraction and its pairing are in L². -/
noncomputable section
open MeasureTheory Submodule
open scoped InnerProductSpace
namespace Strichartz.Free.Stability.Six
open ProductL2
namespace Pack
variable (p : Pack)

def slots := {w : p.more.Space | ∃ (g : PlaneH) (b : Phase), w = tensor g (p.pure (probe b))}

theorem slot_mem (g : PlaneH) : tensor g (p.projected g) ∈ hull p.slots := by
  let M := (hull p.slots).comap (p.insert g).toLinearMap
  suffices hull p.atoms ≤ M from this (p.projected_mem g)
  refine hull_le ((closed p.slots).preimage (p.insert g).continuous) ?_
  rintro _ ⟨b,rfl⟩
  exact generator ⟨g,b,rfl⟩

theorem pairing (g : PlaneH) :
    ‖⟪p.projected g,p.contract g (p.more.projected g)⟫_ℂ‖ = p.more.mass g := by
  have h : ⟪p.more.projected g,tensor g (p.projected g)⟫_ℂ =
      (↑(p.more.mass g) : ℂ) := by
    rw [← test_project (p.more.projected_mem g)]
    change ⟪p.more.projected g,p.more.P (tensor g (p.projected g))⟫_ℂ = _
    rw [p.shrink,inner_self_eq_norm_sq_to_K]
    simp [mass]
  rw [contract_test,norm_inner_symm,h,Complex.norm_real,mass,Real.norm_of_nonneg (sq_nonneg _)]

def Limit (k : ℕ) : Prop :=
  ∀ w ∈ hull p.more.slots, (⟪w,p.exchange w⟫_ℂ).re ≤ ‖p.more.more.P w‖^2 +
    (slotLimit k:ℝ)*(‖w‖^2-‖p.more.more.P w‖^2)

theorem step {k : ℕ} (hl : p.Limit k) {g : PlaneH} (hg : ‖g‖ = 1) :
    p.more.mass g ^ 2 ≤ p.mass g * (p.more.more.mass g +
      ((2*(k:ℝ)+1)/(k:ℝ)^3)*(p.more.mass g - p.more.more.mass g)) := by
  have h := hl _ (p.more.slot_mem g)
  have he : (⟪p.contract g (p.more.projected g),p.contract g (p.more.projected g)⟫_ℂ).re =
      ‖p.contract g (p.more.projected g)‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) (p.contract g (p.more.projected g))
  rw [exchange_contract,he,norm_tensor,hg,one_mul,p.more.shrink] at h
  unfold slotLimit at h
  push_cast at h
  conv_lhs => rw [← p.pairing g]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left h (sq_nonneg _)

end Pack

def Limits : Prop := ∀ n : ℕ, n ≤ 3 → (stack n).Limit (n+2)

theorem compression (h : Limits) {g : PlaneH} (hg : ‖g‖ = 1) :
    Compression (D g) (C g) := by
  refine ⟨one hg,two hg,?_⟩
  rintro (_|_|k) h₁ h₂
  · omega
  · omega
  · exact (stack k).step (h k (by omega)) hg

end Strichartz.Free.Stability.Six
