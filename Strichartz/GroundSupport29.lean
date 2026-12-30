module

public import Strichartz.LineCurve
import all Strichartz.LineCurve

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The low-degree support restriction is a property of the actual
leading tensor square. It is not valid for an arbitrary planar input. -/
noncomputable section
open scoped InnerProductSpace
namespace Strichartz.Free.Decomposition
open Gauss Gauss.Line.Fock
variable {F : H} {ι : Type} (d : Decomposition F ι) {a : ℂ} {p : LineH}
local notation "o₁" => (Sum.inl () : Unit ⊕ ι)

theorem direction_low_support (hp : d.BestLine a p) :
    ∃ c z : ℂ, ‖z‖=1 ∧ p=z • Basis.shifted hp.1.2.1 c 0 ∧
      let e := Basis.shifted hp.1.2.1 c
      (∀ i j : ℕ, (i=1 ∨ i=2 ∨ j=1 ∨ j=2) →
        ⟪d.planeDirection p,Cube.separatedInput (e i) (e j)⟫_ℂ=0) ∧
      (∀ i j : ℕ, 0 < i → 0 < j → i+j < 6 →
        ⟪d.planeDirection p,Cube.separatedInput (e i) (e j)⟫_ℂ=0) := by
  obtain ⟨c,z,hz,he,h₁,h₂⟩ := d.line_tangent hp
  let e := Basis.shifted hp.1.2.1 c
  have hp0 (i : ℕ) (hi : i≠0) : ⟪p,e i⟫_ℂ=0 := by
    rw [he,inner_smul_left]
    have h := e.orthonormal.inner_eq_zero (Ne.symm hi)
    rw [h,mul_zero]
  have hv0 (i : ℕ) (hi : i=1 ∨ i=2) : ⟪d.v o₁,e i⟫_ℂ=0 := by
    rcases hi with rfl | rfl
    · exact h₁
    · exact h₂
  have hzero (i j : ℕ) (hij : i=1 ∨ i=2 ∨ j=1 ∨ j=2) :
      ⟪d.planeDirection p,Cube.separatedInput (e i) (e j)⟫_ℂ=0 := by
    simp only [planeDirection,inner_smul_left,inner_sub_left,lineSquare,Cube.inner_pair]
    rcases hij with hi | hi | hj | hj
    · rw [hv0 i (Or.inl hi),hp0 i (by omega)]
      simp
    · rw [hv0 i (Or.inr hi),hp0 i (by omega)]
      simp
    · rw [hv0 j (Or.inl hj),hp0 j (by omega)]
      simp
    · rw [hv0 j (Or.inr hj),hp0 j (by omega)]
      simp
  refine ⟨c,z,hz,he,hzero,?_⟩
  intro i j hi hj hij
  exact hzero i j (by omega)

theorem direction_degree_three_four_support (hp : d.BestLine a p) :
    ∃ c z : ℂ, ‖z‖=1 ∧ p=z • Basis.shifted hp.1.2.1 c 0 ∧
      let e := Basis.shifted hp.1.2.1 c
      ∀ N i j : ℕ, (N=3 ∨ N=4) → i+j=N → (i,j)≠(N,0) → (i,j)≠(0,N) →
        ⟪d.planeDirection p,Cube.separatedInput (e i) (e j)⟫_ℂ=0 := by
  obtain ⟨c,z,hz,he,_,hs⟩ := d.direction_low_support hp
  refine ⟨c,z,hz,he,?_⟩
  dsimp only
  intro N i j hN hsum hi hj
  have hi' : 0 < i := by
    by_contra h
    have heq : i=0 := by omega
    have heq' : j=N := by omega
    exact hj (Prod.ext heq heq')
  have hj' : 0 < j := by
    by_contra h
    have heq : j=0 := by omega
    have heq' : i=N := by omega
    exact hi (Prod.ext heq' heq)
  exact hs i j hi' hj' (by omega)

theorem direction_complete_support (hp : d.BestLine a p) :
    ∃ c z : ℂ, ‖z‖=1 ∧ p=z • Basis.shifted hp.1.2.1 c 0 ∧
      let e := Basis.shifted hp.1.2.1 c
      (∀ i j : ℕ, i+j < 3 →
        ⟪d.planeDirection p,Cube.separatedInput (e i) (e j)⟫_ℂ=0) ∧
      (∀ i j : ℕ, 0 < i → 0 < j → i+j < 6 →
        ⟪d.planeDirection p,Cube.separatedInput (e i) (e j)⟫_ℂ=0) := by
  obtain ⟨c,z,hz,he,hforbid,hboth⟩ := d.direction_low_support hp
  let e := Basis.shifted hp.1.2.1 c
  have hpair : lineSquare p=(z*z) • Cube.separatedInput (e 0) (e 0) := by
    rw [lineSquare,he,Cube.separatedInput,tensor_smul,map_smul]
    rfl
  have hground : ⟪d.planeDirection p,Cube.separatedInput (e 0) (e 0)⟫_ℂ=0 := by
    have hh := d.direction_perp hp
    rw [hpair,inner_smul_right] at hh
    have hzne : z≠0 := by intro h; simp [h] at hz
    exact (mul_eq_zero.mp hh).resolve_left (mul_ne_zero hzne hzne)
  refine ⟨c,z,hz,he,?_,hboth⟩
  intro i j hij
  by_cases hi : i=0
  · by_cases hj : j=0
    · subst i; subst j; exact hground
    · exact hforbid i j (by omega)
  · exact hforbid i j (by omega)

end Strichartz.Free.Decomposition
