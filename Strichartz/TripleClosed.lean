module

public import Strichartz.TripleExpand
import all Strichartz.TripleExpand

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The invariant span is closed at every homogeneous degree.
Thus it suffices to verify the coefficient identity for a single generator. -/
noncomputable section
open Finset Submodule
open scoped InnerProductSpace
namespace Strichartz.TripleBlock
open Free ProductL2

abbrev Shell (n : ℕ) := { i : ℕ × ℕ × ℕ // i.1+i.2.1+i.2.2 = n }

def synth (n : ℕ) : (Col n → ℂ) →ₗ[ℂ] (Shell n → ℂ) where
  toFun z i := coeff n z i.val.1 i.val.2.1 i.val.2.2
  map_add' z w := by ext i; simp [coeff,add_mul,sum_add_distrib]
  map_smul' u z := by ext i; simp [coeff,mul_assoc,mul_sum]

def restrict (e : Basis₁) (n : ℕ) : TripleH →ₗ[ℂ] (Shell n → ℂ) where
  toFun y i := coords e y i.val.1 i.val.2.1 i.val.2.2
  map_add' y w := by ext i; simp [coords,inner_add_right,add_div]
  map_smul' c y := by ext i; simp [coords,inner_smul_right,mul_div_assoc]

theorem span_project (e : Basis₁) (S : Set LineH) (v : LineH)
    (h : ∀ p ∈ S, ∀ n : ℕ, ∃ z : Col n → ℂ, ∀ a b c : ℕ, a+b+c=n →
      lineCoeff e p a * lineCoeff e p b * lineCoeff e p c = entry (poly n z) a b c)
    (n : ℕ) : ∃ z : Col n → ℂ, ∀ a b c : ℕ, a+b+c=n →
      coords e (threeProj S v v v) a b c = entry (poly n z) a b c := by
  let W := (LinearMap.range (synth n)).comap (restrict e n)
  have hc : Continuous (restrict e n) := by
    apply continuous_pi
    intro i
    change Continuous (fun y : TripleH => coords e y i.val.1 i.val.2.1 i.val.2.2)
    unfold coords
    fun_prop
  have hw : IsClosed (W : Set TripleH) :=
    (LinearMap.range (synth n)).closed_of_finiteDimensional.preimage hc
  have hs : (span ℂ ((fun p : LineH => three p p p) '' S)).topologicalClosure ≤ W := by
    apply Submodule.topologicalClosure_minimal _ _ hw
    refine span_le.mpr ?_
    rintro _ ⟨p,hp,rfl⟩
    obtain ⟨z,hz⟩ := h p hp n
    refine ⟨z,?_⟩
    funext i
    obtain ⟨⟨a,b,c⟩,hi⟩ := i
    change coeff n z a b c = coords e (three p p p) a b c
    rw [factor,hz a b c hi,poly_entry n a b c hi]
  have hx : threeProj S v v v ∈ W :=
    hs (starProjection_apply_mem _ _)
  obtain ⟨z,hz⟩ := hx
  refine ⟨z,fun a b c habc => ?_⟩
  rw [poly_entry n a b c habc]
  exact (congrFun hz ⟨(a,b,c),habc⟩).symm

end Strichartz.TripleBlock
