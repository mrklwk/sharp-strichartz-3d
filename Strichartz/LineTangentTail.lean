module

public import Strichartz.LineTangent
import all Strichartz.LineTangent

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The full line remainder lies in Hermite degrees three and above.
The two series for its vector and squared mass use the same basis. -/
noncomputable section
open scoped InnerProductSpace
namespace Strichartz.Free.Decomposition
open Gauss Gauss.Line.Fock Finset
variable {F : H} {ι : Type} (d : Decomposition F ι) {a : ℂ} {p : LineH}
local notation "o₁" => (Sum.inl () : Unit ⊕ ι)

theorem line_remainder_low (hp : d.BestLine a p) :
    ∃ c z : ℂ, ‖z‖ = 1 ∧ p = z • Basis.shifted hp.1.2.1 c 0 ∧
      ∀ i : ℕ, i < 3 → ⟪d.lineRemainder p,Basis.shifted hp.1.2.1 c i⟫_ℂ = 0 := by
  obtain ⟨c,z,hz,he,h₁,h₂⟩ := d.line_tangent hp
  let e := Basis.shifted hp.1.2.1 c
  have ho (i : ℕ) (hi : 0 ≠ i) : ⟪p,e i⟫_ℂ = 0 := by
    have hh : ⟪e 0,e i⟫_ℂ = 0 := e.orthonormal.2 hi
    rw [show p = z • e 0 from he,inner_smul_left,hh,mul_zero]
  have hz' : z ≠ 0 := fun h => by simp [h] at hz
  refine ⟨c,z,hz,he,?_⟩
  intro i hi
  change ⟪d.lineRemainder p,e i⟫_ℂ = 0
  by_cases hi' : i = 0
  · subst i
    have ht := d.line_remainder_perp hp
    have hh : ⟪d.lineRemainder p,z • e 0⟫_ℂ = 0 := by
      exact (congrArg (fun v => ⟪d.lineRemainder p,v⟫_ℂ) he.symm).trans ht
    rw [inner_smul_right] at hh
    exact (mul_eq_zero.mp hh).resolve_left hz'
  rw [lineRemainder,inner_sub_left,inner_smul_left,ho i (Ne.symm hi'),mul_zero,sub_zero]
  rcases (show i=1 ∨ i=2 by omega) with rfl | rfl
  · exact h₁
  · exact h₂

theorem line_tangent_tail (hp : d.BestLine a p) :
    ∃ c z : ℂ, ‖z‖ = 1 ∧ p = z • Basis.shifted hp.1.2.1 c 0 ∧
      let e := Basis.shifted hp.1.2.1 c
      let r := d.lineRemainder p
      (∀ i : ℕ, i < 3 → ⟪r,e i⟫_ℂ = 0) ∧
      HasSum (fun n : ℕ => ⟪e (n+3),r⟫_ℂ • e (n+3)) r ∧
      HasSum (fun n : ℕ => ‖⟪r,e (n+3)⟫_ℂ‖^2) (d.miss p) := by
  obtain ⟨c,z,hz,he,h⟩ := d.line_remainder_low hp
  let e := Basis.shifted hp.1.2.1 c
  let r := d.lineRemainder p
  have h₀ : ∀ i : ℕ, i < 3 → ⟪r,e i⟫_ℂ = 0 := h
  refine ⟨c,z,hz,he,h,?_,?_⟩
  · have hv : HasSum (fun i => ⟪e i,r⟫_ℂ • e i) r := by
      simpa only [HilbertBasis.repr_apply_apply] using e.hasSum_repr r
    rw [hasSum_nat_add_iff (f:=fun i => ⟪e i,r⟫_ℂ • e i) 3,sum_eq_zero (fun i hi =>
      by rw [inner_eq_zero_symm.mp (h₀ i (mem_range.mp hi)),zero_smul]),add_zero]
    exact hv
  · rw [hasSum_nat_add_iff (f:=fun i => ‖⟪r,e i⟫_ℂ‖^2) 3,sum_eq_zero (fun i hi => by simp [h₀ i (mem_range.mp hi)]),add_zero,
      ← d.line_remainder_sq hp]
    exact ProductL2.basis_tight e r

end Strichartz.Free.Decomposition
