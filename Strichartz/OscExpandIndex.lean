module

public import Strichartz.BasisCutoff
import all Strichartz.BasisCutoff

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Regrouping the finite plane, center, and difference indices.
The new radial degree is the sum of the old radial degree and half
the (even) difference degree. -/
noncomputable section
open Finset
namespace Strichartz.Free.Gauss.Signed.Coordinates
open Projection.Schur

private abbrev InputIndex := Mode × ℕ × ℕ
private abbrev OutputIndex := Σ _ : Hermites.Index, ℕ

private def inputBox (N : ℕ) : Finset InputIndex :=
  modeBox N ×ˢ range (2*N+1) ×ˢ range (N+1)

private def outputBox (N : ℕ) : Finset OutputIndex :=
  (blockBox N).sigma fun T => range (T.1+1)

private def packIndex : InputIndex → OutputIndex
  | ((i,l,r),k,j) => ⟨(i+j,l,r,k),i⟩

private def unpackIndex : OutputIndex → InputIndex
  | ⟨(n,l,r,k),i⟩ => ((i,l,r),k,n-i)

private theorem unpack_pack : Function.LeftInverse unpackIndex packIndex := by
  rintro ⟨⟨i,l,r⟩,k,j⟩
  simp [packIndex,unpackIndex]

private theorem pack_subset (N : ℕ) :
    (inputBox N).image packIndex ⊆ outputBox N := by
  intro x hx
  obtain ⟨⟨⟨i,l,r⟩,k,j⟩,hi,rfl⟩ := mem_image.mp hx
  simp only [inputBox,outputBox,modeBox,blockBox,packIndex,mem_sigma,
    mem_product,mem_range,mem_univ,true_and,and_true] at hi ⊢
  omega

private theorem unpack_outside (N : ℕ) (x : OutputIndex)
    (hx : x ∈ outputBox N) (hn : x ∉ (inputBox N).image packIndex) :
    N < (unpackIndex x).1.1 ∨ N < (unpackIndex x).2.2 := by
  rcases x with ⟨⟨n,l,r,k⟩,i⟩
  simp only [outputBox,blockBox,mem_sigma,mem_product,mem_range,mem_univ,true_and] at hx
  simp only [unpackIndex]
  by_contra! h
  apply hn
  refine mem_image.mpr ⟨((i,l,r),k,n-i),?_,?_⟩
  · simp only [inputBox,modeBox,mem_product,mem_range,mem_univ,and_true]
    omega
  · simp only [packIndex,Nat.add_sub_of_le (show i ≤ n by omega)]

theorem regroup_blocks (N : ℕ) (f : Mode → ℕ → ℕ → ℂ)
    (hz : ∀ d k j, N < d.1 ∨ N < j → f d k j = 0) :
    (∑ d ∈ modeBox N, ∑ k ∈ range (2*N+1), ∑ j ∈ range (N+1), f d k j) =
      ∑ T ∈ blockBox N, ∑ i ∈ range (T.1+1), f (i,T.2.1,T.2.2.1) T.2.2.2 (T.1-i) := by
  let g := fun x : InputIndex => f x.1 x.2.1 x.2.2
  calc
    _ = ∑ x ∈ inputBox N, g x := by
      simp only [inputBox,g,sum_product]
    _ = ∑ x ∈ (inputBox N).image packIndex, g (unpackIndex x) := by
      rw [sum_image unpack_pack.injective.injOn]
      exact sum_congr rfl fun i _ => congrArg g (unpack_pack i).symm
    _ = ∑ x ∈ outputBox N, g (unpackIndex x) := by
      apply sum_subset (pack_subset N)
      intro x hx hn
      exact hz _ _ _ (unpack_outside N x hx hn)
    _ = _ := by rw [outputBox,sum_sigma]; rfl

end Strichartz.Free.Gauss.Signed.Coordinates
