module

public import Strichartz.SphAssemble
import all Strichartz.SphAssemble
public import Strichartz.SphFee
import all Strichartz.SphFee
public import Strichartz.SphRepro
import all Strichartz.SphRepro
public import Strichartz.SphMean
import all Strichartz.SphMean

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Terms absent from the low-degree list

Angular orders outside the triangle give zero. Within the triangle
there are three more unordered triples with vanishing radial moment. -/
noncomputable section
open Finset
open scoped ComplexConjugate
namespace Strichartz.Free.Gauss.Zonal
open Cost Spectrum Tensor

theorem spherical (μ : SphereMean) : Spherical μ sphMul :=
  ⟨sph_repro μ,sph_product,sphMul_zero⟩

variable (μ : SphereMean) (S : Finset R3) (u v z : R3 → ℂ)

theorem value3_bound (a b c : Index) :
    value3 μ S u v z a b c ^ 2 ≤
      (sphRate sphMul a b c (sphFactor a b c) * sphMass S z c) *
        (sphMass S u a * sphMass S v b) := by
  have hd : Set.InjOn Prod.snd (↑({c} : Finset Index) : Set Index) := by simp
  simpa only [sum_singleton] using sph_pair_bound μ S u v z (spherical μ) a b {c} hd

theorem value3_outside (a b c : Index) (h : a.2+b.2 < c.2) :
    value3 μ S u v z a b c = 0 := by
  have hb := value3_bound μ S u v z a b c
  rw [sphRate,sphMul_zero _ _ _ h,Rat.cast_zero,mul_zero,zero_mul,zero_div,zero_mul,
    zero_mul] at hb
  exact sq_eq_zero_iff.mp (le_antisymm hb (sq_nonneg _))

private theorem radial_zeros (a b c : Index)
    (h : [(1,3,1,6,2,9),(1,3,0,8,2,9),(2,2,0,6,3,6),
      (1,6,1,3,2,9),(0,8,1,3,2,9),(0,6,2,2,3,6)].contains
        (a.1,a.2,b.1,b.2,c.1,c.2) = true) :
    fastRad a b c = 0 := by
  rcases a with ⟨i,j⟩
  rcases b with ⟨k,l⟩
  rcases c with ⟨m,n⟩
  simp only [List.contains_iff_mem,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with h|h|h|h|h|h <;>
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ <;> decide +kernel

theorem value3_slot (a b c : Index) (h : slot a b c ≠ true) :
    value3 μ S u v z a b c = 0 := by
  by_cases h₁ : b.2+c.2 < a.2
  · rw [value3_cycle]
    exact value3_outside μ S v z u _ _ _ h₁
  by_cases h₂ : c.2+a.2 < b.2
  · rw [value3_cycle,value3_cycle]
    exact value3_outside μ S z u v _ _ _ h₂
  by_cases h₃ : a.2+b.2 < c.2
  · exact value3_outside μ S u v z _ _ _ h₃
  have hz : (cubicQ a b c:ℝ) = 0 := by
    rw [← sq_eq_zero_iff,fastRad_sq,radial_zeros a b c]
    · simp
    · unfold slot at h
      simp only [decide_eq_true (show a.2 ≤ b.2+c.2 ∧ b.2 ≤ a.2+c.2 ∧ c.2 ≤ a.2+b.2 by omega),
        Bool.true_and,Bool.not_eq_true,ne_eq] at h
      have hh (v : Bool) (hv : (!v) = false) : v = true := by cases v <;> simp at hv ⊢
      exact hh _ h
  simp [value3,sphAtom,hz]

def origValue (a b c : Index) := value3 μ S z z (fun r => conj (z r)) a b c

theorem orig_allowed (hr : Cancel S (fun x => (z x).re)) (hi : Cancel S (fun x => (z x).im))
    (a b c : Index) (h : ¬(Allowed a.1 a.2 ∧ Allowed b.1 b.2 ∧ Allowed c.1 c.2)) :
    origValue μ S z a b c = 0 := by
  have hz (i : Index) (hn : ¬Allowed i.1 i.2) : sphMass S z i = 0 := by
    rw [sphMass_raw,raw,weight_zero S _ hr _ _ hn,weight_zero S _ hi _ _ hn,add_zero]
  have ht := value3_bound μ S z z (fun x => conj (z x)) a b c
  rw [sphMass_conj] at ht
  unfold origValue
  apply sq_eq_zero_iff.mp
  refine le_antisymm (ht.trans ?_) (sq_nonneg _)
  by_cases ha : Allowed a.1 a.2
  · by_cases hb : Allowed b.1 b.2
    · rw [hz c (fun hc => h ⟨ha,hb,hc⟩),mul_zero,zero_mul]
    · rw [hz b hb,mul_zero,mul_zero]
  · rw [hz a ha,zero_mul,mul_zero]

end Strichartz.Free.Gauss.Zonal
