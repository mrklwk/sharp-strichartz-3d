module

public import Strichartz.WeightedLowTensorSquare
import all Strichartz.WeightedLowTensorSquare

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Exact finite grouping of a tensor square by the sum of its radial indices. -/
noncomputable section
open MeasureTheory Finset
open scoped InnerProductSpace
namespace Strichartz.Free.Gauss.Signed.Coordinates.WeightedLow
open ProductL2
open Projection.Schur.WeightedLow (indices low)

def energySet (S : Finset ℕ) : Finset ℕ := (S ×ˢ S).image (fun p => p.1+p.2)
def fiber (S : Finset ℕ) (H : ℕ) : Finset (ℕ × ℕ) :=
  (S ×ˢ S).filter (fun p => p.1+p.2=H)

theorem fiber_sum {E : Type*} [AddCommMonoid E] (S : Finset ℕ) (H l : ℕ)
    (F : ℕ → ℕ → E) (hF : ∀ i j,F i j≠0 → low l≤ i ∧ low l≤ j) :
    (∑ p ∈ fiber S H,F p.1 p.2)=
      ∑ i ∈ indices H l,if i∈S ∧ H-i∈S then F i (H-i) else 0 := by
  classical
  apply sum_bij_ne_zero (fun p _ _ => p.1)
  · intro p hp hp₀
    obtain ⟨hpS,hpH⟩ := mem_filter.mp hp
    obtain ⟨hi,hj⟩ := hF p.1 p.2 hp₀
    simp only [indices,mem_filter,mem_range]
    exact ⟨by omega,hi,by omega⟩
  · intro p hp hp₀ q hq hq₀ he
    have hpH := (mem_filter.mp hp).2
    have hqH := (mem_filter.mp hq).2
    exact Prod.ext he (by omega)
  · intro i hi hi₀
    have hmem : i∈S ∧ H-i∈S := by
      by_contra h
      exact hi₀ (if_neg h)
    have hiH : i≤H := by
      have ht := mem_range.mp (mem_filter.mp hi).1
      omega
    refine ⟨(i,H-i),?_,?_,rfl⟩
    · apply mem_filter.mpr
      exact ⟨mem_product.mpr hmem,by omega⟩
    · simpa only [if_pos hmem] using hi₀
  · intro p hp hp₀
    obtain ⟨hpS,hpH⟩ := mem_filter.mp hp
    obtain ⟨hi,hj⟩ := mem_product.mp hpS
    have he : H-p.1=p.2 := by omega
    rw [he,if_pos ⟨hi,hj⟩]

variable {p : PlaneH} {hp : Width (1:ℂ) p} (w : Coordinates hp)

def fiberBlock (S : Finset ℕ) (H l : ℕ) (s : Fin 2) (c : ℕ → ℂ) : TensorH :=
  ∑ p ∈ fiber S H,(c p.1*c p.2) •
    tensor (w.modes (p.1,l,s)) (w.modes (p.2,l,s))

theorem fiberBlock_eq (S : Finset ℕ) (H l : ℕ) (s : Fin 2) (c : ℕ → ℂ)
    (hc : ∀ n,2*n+l≤2 → c n=0) :
    fiberBlock w S H l s c=tensorBlock w H l s (squareCoeff S H c) := by
  have hF (i j : ℕ) (h : (c i*c j) •
      tensor (w.modes (i,l,s)) (w.modes (j,l,s))≠0) : low l≤ i ∧ low l≤ j := by
    have hi : c i≠0 := by intro he; apply h; rw [he,zero_mul,zero_smul]
    have hj : c j≠0 := by intro he; apply h; rw [he,mul_zero,zero_smul]
    exact ⟨Angular.radial_lower_of_degree (by by_contra he; exact hi (hc i (by omega))),
      Angular.radial_lower_of_degree (by by_contra he; exact hj (hc j (by omega)))⟩
  rw [fiberBlock,fiber_sum S H l _ hF]
  unfold tensorBlock
  apply sum_congr rfl
  intro i hi
  simp only [squareCoeff,tensorMode]
  split_ifs <;> simp only [zero_smul]

theorem tensor_square_fibers (S : Finset ℕ) (l : ℕ) (s : Fin 2) (c : ℕ → ℂ) :
    tensor (angularFinite w S l s c) (angularFinite w S l s c)=
      ∑ H ∈ energySet S,fiberBlock w S H l s c := by
  rw [angularFinite,tensor_sum]
  let F := fun p : ℕ × ℕ => (c p.1*c p.2) •
    tensor (w.modes (p.1,l,s)) (w.modes (p.2,l,s))
  have he : (∑ p ∈ S ×ˢ S,F p)=∑ i ∈ S,∑ j ∈ S,F (i,j) := sum_product S S F
  rw [←he]
  exact (sum_fiberwise_of_maps_to
    (fun p hp => mem_image_of_mem (fun p : ℕ × ℕ => p.1+p.2) hp) F).symm

theorem fiber_block_norm (S : Finset ℕ) (H l : ℕ) (s : Fin 2) (hs : ¬(l=0 ∧ s=1))
    (c : ℕ → ℂ) (hc : ∀ n,2*n+l≤2 → c n=0) :
    ‖fiberBlock w S H l s c‖^2=∑ p ∈ fiber S H,‖c p.1*c p.2‖^2 := by
  rw [fiberBlock_eq w S H l s c hc,tensor_block_norm w H l s hs]
  rw [fiber_sum S H l (fun i j => ‖c i*c j‖^2) (by
    intro i j hij
    have hn : c i*c j≠0 := by intro he; exact hij (by simp [he])
    have hi := left_ne_zero_of_mul hn
    have hj := right_ne_zero_of_mul hn
    exact ⟨Angular.radial_lower_of_degree (by by_contra he; exact hi (hc i (by omega))),
      Angular.radial_lower_of_degree (by by_contra he; exact hj (hc j (by omega)))⟩)]
  apply sum_congr rfl
  intro i hi
  simp only [squareCoeff]
  split_ifs <;> simp

theorem fiber_norm_total (S : Finset ℕ) (l : ℕ) (s : Fin 2) (hs : ¬(l=0 ∧ s=1))
    (c : ℕ → ℂ) (hc : ∀ n,2*n+l≤2 → c n=0) :
    (∑ H ∈ energySet S,‖fiberBlock w S H l s c‖^2)=(∑ i ∈ S,‖c i‖^2)^2 := by
  simp_rw [fiber_block_norm w S _ l s hs c hc]
  rw [show (∑ H ∈ energySet S,∑ p ∈ fiber S H,‖c p.1*c p.2‖^2)=
      ∑ p ∈ S ×ˢ S,‖c p.1*c p.2‖^2 from
    sum_fiberwise_of_maps_to (fun p hp => mem_image_of_mem (fun p : ℕ × ℕ => p.1+p.2) hp) (fun p => ‖c p.1*c p.2‖^2)]
  rw [sum_product,sq,mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [sum_mul]
  apply sum_congr rfl
  intro j hj
  simp only [norm_mul,mul_pow]
  ring

end Strichartz.Free.Gauss.Signed.Coordinates.WeightedLow
