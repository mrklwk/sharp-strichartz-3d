module

public import Strichartz.GroundSupport29
import all Strichartz.GroundSupport29
public import Strichartz.BasisAngular
import all Strichartz.BasisAngular
public import Strichartz.WeightedLowMatrix
import all Strichartz.WeightedLowMatrix

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The actual normalized tensor-square remainder has no oscillator
energy zero, one, or two. Circular rotation preserves this restriction. -/
noncomputable section
open Finset
open scoped InnerProductSpace
namespace Strichartz.Free.Gauss.Signed.Angular

theorem low_support {u : PlaneH} {b : ℕ × ℕ → PlaneH}
    (h : ∀ i j : ℕ,i+j≤2 → ⟪u,b (i,j)⟫_ℂ=0)
    (i l : ℕ) (s : Fin 2) (hn : 2*i+l≤2) :
    ⟪u,mode b (i,l,s)⟫_ℂ=0 := by
  unfold mode
  split
  · exact inner_zero_right _
  · rw [inner_smul_right,mix,inner_sum]
    have hz : ∀ r : Fin ((index (i,l,s)).1+1),
        ⟪u,(Stability.Hermite.R (index (i,l,s)).1 r (index (i,l,s)).2:ℂ) •
          (Complex.I^r.val • b ((index (i,l,s)).1-r.val,r.val))⟫_ℂ=0 := by
      intro r
      rw [inner_smul_right,inner_smul_right,h _ _ (by
        have hr := r.isLt
        simp only [index] at hr ⊢
        omega),mul_zero,mul_zero]
    rw [sum_eq_zero (fun r _ => hz r),mul_zero]

theorem radial_lower_of_degree {i l : ℕ} (h : 3≤2*i+l) :
    Strichartz.Projection.Schur.WeightedLow.low l ≤ i := by
  unfold Strichartz.Projection.Schur.WeightedLow.low
  omega

end Strichartz.Free.Gauss.Signed.Angular

namespace Strichartz.Free.Decomposition
open Gauss Gauss.Line.Fock
variable {F : H} {ι : Type} (d : Decomposition F ι) {a : ℂ} {p : LineH}

theorem direction_cartesian_low (hp : d.BestLine a p) :
    ∃ c z : ℂ, ‖z‖=1 ∧ p=z • Basis.shifted hp.1.2.1 c 0 ∧
      let e := Basis.shifted hp.1.2.1 c
      ∀ i j : ℕ,i+j≤2 → ⟪d.planeDirection p,Cube.separatedInput (e i) (e j)⟫_ℂ=0 := by
  obtain ⟨c,z,hz,he,hs,_⟩ := d.direction_low_support hp
  let e := Basis.shifted hp.1.2.1 c
  have hz' : z≠0 := fun h => by simp [h] at hz
  have hground : lineSquare p=(z*z) • Cube.separatedInput (e 0) (e 0) := by
    rw [lineSquare,he,Cube.separatedInput,tensor_smul,map_smul]
    rfl
  have hzero : ⟪d.planeDirection p,Cube.separatedInput (e 0) (e 0)⟫_ℂ=0 := by
    have h := d.direction_perp hp
    rw [hground,inner_smul_right] at h
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero hz' hz')
  refine ⟨c,z,hz,he,?_⟩
  dsimp only
  intro i j hij
  by_cases hi : i=0
  · by_cases hj : j=0
    · simpa only [hi,hj] using hzero
    · exact hs i j (by omega)
  · exact hs i j (by omega)

theorem direction_angular_low (hp : d.BestLine a p) :
    ∃ c z : ℂ, ‖z‖=1 ∧ p=z • Basis.shifted hp.1.2.1 c 0 ∧
      let e := Basis.shifted hp.1.2.1 c
      ∀ i l : ℕ, ∀ s : Fin 2,2*i+l≤2 →
        ⟪d.planeDirection p,Signed.Angular.mode
          (fun n : ℕ × ℕ => Cube.separatedInput (e n.1) (e n.2)) (i,l,s)⟫_ℂ=0 := by
  obtain ⟨c,z,hz,he,hs⟩ := d.direction_cartesian_low hp
  refine ⟨c,z,hz,he,?_⟩
  exact Signed.Angular.low_support hs

end Strichartz.Free.Decomposition
