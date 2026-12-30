module

public import Strichartz.BasisCollisionDefs
import all Strichartz.BasisCollisionDefs
public import Strichartz.HermiteFrame
import all Strichartz.HermiteFrame

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! A single two-particle projection identity supplies both the mixed
term and every tilt of the one-particle coefficients. In the mixed term
the two endpoints coincide at total index zero, where the projection
keeps the full coefficient. -/
noncomputable section
open Finset
open scoped InnerProductSpace
namespace Strichartz.Free.Stability.Hermite
open ProductL2 Gauss

variable {e : Index → PlaneH} {g G : PlaneH} {a : ℂ}

private theorem part_coeff (ho : Orthonormal ℂ e) (h₀ : e (0,0) = G) (i : Index) :
    ⟪e i,part g G⟫_ℂ = if i=(0,0) then ⟪e (0,0),g⟫_ℂ else 0 := by
  rw [part,← h₀,inner_smul_right,orthonormal_iff_ite.mp ho]
  split <;> simp

private theorem tilt_coeff (ho : Orthonormal ℂ e) (h₀ : e (0,0) = G) (l : ℝ) (i : Index) :
    ⟪e i,move g G (-(l/2))⟫_ℂ = change (fun j => ⟪e j,g⟫_ℂ) l i := by
  rw [move,inner_sub_right,inner_smul_right,part_coeff ho h₀,change]
  by_cases hi : i=(0,0)
  · subst i
    simp
    ring
  · simp [hi]

private theorem mixed_coeff (ho : Orthonormal ℂ e) (h₀ : e (0,0) = G)
    (t i : Index) (hi : i ∈ box t.1 t.2) :
    pairCoeff e (tensor (part g G) g + tensor g (part g G)) t i =
      ends t.1 t.2 (⟪e (0,0),g⟫_ℂ * ⟪e t,g⟫_ℂ) i := by
  have he : other t.1 t.2 i = (0,0) ↔ i = t := by
    simp only [box,mem_product,mem_range] at hi
    simp only [other,Prod.ext_iff]
    omega
  rw [pairCoeff,inner_add_right,inner_tensor,inner_tensor,
    part_coeff ho h₀,part_coeff ho h₀,ends]
  simp only [he,Prod.mk.eta]
  congr 1
  · by_cases h : i=(0,0)
    · subst i
      simp [other]
    · simp [h]
  · by_cases h : i=t
    · subst i
      simp [mul_comm]
    · simp [h]

private theorem mixed_zero (v : Index → ℂ) :
    (∑ i ∈ box 0 0, ‖v i‖^2) - projected 0 0 v = 0 := by
  simp [box,projected,cols,Z,R,K_first]

private theorem mixed_block (ho : Orthonormal ℂ e) (h₀ : e (0,0) = G) (t : Index) :
    let v := pairCoeff e (tensor (part g G) g + tensor g (part g G)) t
    mixed (fun i => ⟪e i,g⟫_ℂ) t =
      (∑ i ∈ box t.1 t.2, ‖v i‖^2) - projected t.1 t.2 v := by
  by_cases ht : t=(0,0)
  · subst t
    simp [mixed,mixed_zero]
  simp only [mixed,if_neg ht]
  congr 1
  · apply sum_congr rfl
    intro i hi
    rw [mixed_coeff ho h₀ t i hi]
  · unfold projected
    apply sum_congr rfl
    intro r _
    congr 2
    apply sum_congr rfl
    intro i hi
    rw [mixed_coeff ho h₀ t i hi]

theorem frame_of_pairCoeff (hG : Width a G) (ho : Orthonormal ℂ e) (h₀ : e (0,0) = G)
    (hs : supported (fun i => ⟪e i,g⟫_ℂ))
    (hm : HasSum (y (fun i => ⟪e i,g⟫_ℂ)) (1-overlap g G))
    (hq : ∀ F : PairH, HasSum (fun t : Index =>
      (∑ i ∈ box t.1 t.2, ‖pairCoeff e F t i‖^2) - projected t.1 t.2 (pairCoeff e F t))
      (‖Q F‖^2)) : Nonempty (Frame g G) := by
  refine ⟨⟨fun i => ⟪e i,g⟫_ℂ,hs,?_,hm,?_,?_⟩⟩
  · rw [h₀,overlap,norm_inner_symm]
  · exact (hq (tensor (part g G) g + tensor g (part g G))).congr_fun (mixed_block ho h₀)
  · intro l
    have ht := hq (tensor (move g G (-(l/2))) (move g G (-(l/2))))
    rw [move_Q hG,Complex.ofReal_neg,neg_smul,sub_neg_eq_add] at ht
    have he (t : Index) :
        pairCoeff e (tensor (move g G (-(l/2))) (move g G (-(l/2)))) t =
          square (change (fun i => ⟪e i,g⟫_ℂ) l) t.1 t.2 := by
      funext i
      rw [pairCoeff,inner_tensor,tilt_coeff ho h₀,tilt_coeff ho h₀,square]
    simp_rw [he] at ht
    exact ht

end Strichartz.Free.Stability.Hermite
