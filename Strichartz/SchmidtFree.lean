module

public import Strichartz.SchmidtL2
import all Strichartz.SchmidtL2
public import Strichartz.FactorFlowFourier
import all Strichartz.FactorFlowFourier
public import Strichartz.LinearVersion
import all Strichartz.LinearVersion
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
import all Mathlib.MeasureTheory.Measure.SeparableMeasure

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # The actual leading Schmidt term of a three-dimensional L² input -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace ENNReal
namespace Strichartz.Free

structure Decomposition (F : H) (ι : Type) where
  g : Unit ⊕ ι → PlaneH
  v : Unit ⊕ ι → LineH
  a : Unit ⊕ ι → ℝ
  unit : ‖F‖ = 1
  plane : Orthonormal ℂ g
  line : Orthonormal ℂ v
  positive : ∀ i, 0 < a i
  leading : ∀ i, a i ≤ a (.inl ())
  mass : HasSum (fun i => a i ^ 2) 1
  expansion : HasSum (fun i => (a i:ℂ) • ProductL2.tensor (g i) (v i)) (joinL2.symm F)

theorem decomposition {F : H} (h : ‖F‖ = 1) :
    ∃ (ι : Type) (_ : Countable ι), Nonempty (Decomposition F ι) := by
  letI : Fact ((2:ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  have hu : ‖joinL2.symm F‖ = 1 := by rw [joinL2.symm.norm_map,h]
  obtain ⟨ι,hi,g,v,a,hg,hv,ha,hmax,hs,he⟩ := ProductL2.top_schmidt hu
  exact ⟨ι,hi,⟨⟨g,v,a,h,hg,hv,ha,hmax,hs,he⟩⟩⟩

namespace Decomposition
variable {F : H} {ι : Type} (d : Decomposition F ι)

def G := separatedInput (d.g (.inl ())) (d.v (.inl ()))
def first : ℝ := d.a (.inl ())
def tail : ℝ := Real.sqrt (1-d.first^2)
def t : ℝ := d.tail / d.first
def R : H := d.tail⁻¹ • (F - d.first • d.G)
def b (i : ι) := d.a (.inr i) / d.tail

theorem G_unit : ‖d.G‖ = 1 := by
  rw [G,factor_norm,d.plane.norm_eq_one,d.line.norm_eq_one,one_mul]

theorem first_pos : 0 < d.first := d.positive _

theorem series :
    HasSum (fun i => (d.a i:ℂ) • separatedInput (d.g i) (d.v i)) F := by
  simpa only [Function.comp_def,map_smul,LinearIsometryEquiv.apply_symm_apply,separatedInput]
    using d.expansion.map joinL2 joinL2.continuous

theorem tail_series :
    HasSum (fun i => (d.a (.inr i):ℂ) • separatedInput (d.g (.inr i)) (d.v (.inr i)))
      (F - d.first • d.G) := by
  simpa only [Equiv.refl_apply,Complex.coe_smul,first,G] using
    Svd.split_sum (Equiv.refl (Unit ⊕ ι)) d.series

theorem tail_mass : HasSum (fun i => d.a (.inr i)^2) (1 - d.first^2) :=
  Svd.split_sum (Equiv.refl (Unit ⊕ ι)) d.mass

theorem tail_pos [Nonempty ι] : 0 < d.tail := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  apply Real.sqrt_pos.mpr
  exact (pow_pos (d.positive (.inr i)) 2).trans_le (le_hasSum d.tail_mass i (fun _ _ => sq_nonneg _))

end Decomposition
end Strichartz.Free
