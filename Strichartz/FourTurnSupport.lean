module

public import Strichartz.FourRotate
import all Strichartz.FourRotate

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The low-coordinate condition in Cartesian and circular form. -/
noncomputable section
open Finset
namespace Strichartz.Free.Stability.Hermite.Four

def clean (g : Index → ℂ) :=
  ∀ i, (i.1=1 ∨ i.1=2 ∨ i.2=1 ∨ i.2=2) → g i = 0

theorem turn_zero (g : Index → ℂ) : turn g (0,0) = g (0,0) := by
  simp [turn,R,K_first]

theorem turn_low {g : Index → ℂ} (hg : clean g) (i : Index)
    (hi : i.1+i.2=1 ∨ i.1+i.2=2) : turn g i = 0 := by
  refine sum_eq_zero fun j hj => ?_
  rw [hg (i.1+i.2-j,j) (by simp only; simp only [mem_range] at hj; omega),mul_zero,mul_zero]

theorem square_low {g : Index → ℂ} (hg : clean g) (a b : ℕ) (hab : 3 ≤ a+b)
    (i : Index) (hi : i ∈ forbidden a b) : square (turn g) a b i = 0 := by
  simp only [forbidden,mem_filter,box,mem_product,mem_range_succ_iff] at hi
  rw [square]
  by_cases h : i.1+i.2 = 1 ∨ i.1+i.2 = 2
  · rw [turn_low hg _ h,zero_mul]
  have ht : (other a b i).1+(other a b i).2 = 1 ∨ (other a b i).1+(other a b i).2 = 2 := by
    simp only [other]
    omega
  rw [turn_low hg _ ht,mul_zero]

theorem turn_short {g : Index → ℂ} (hg : clean g) (n : ℕ) (hn : 3 ≤ n) (hl : n ≤ 4)
    (b : ℕ) (hb : b ∈ range (n+1)) (c : ℂ) :
    c * turn g (n-b,b) = amp n b (c*g (n,0)) (c*((-Complex.I)^n*g (0,n))) := by
  have he := mem_range_succ_iff.mp hb
  simp only [turn,Nat.sub_add_cancel he]
  let f := fun j => (R n j b : ℂ)*((-Complex.I)^j*g (n-j,j))
  have hs : (∑ j ∈ range (n+1), f j) = f 0 + f n := by
    have hsub : ({0,n} : Finset ℕ) ⊆ range (n+1) := by
      simp [insert_subset_iff]
    rw [← sum_subset hsub, sum_pair (by omega)]
    intro j hj h
    simp only [mem_insert,mem_singleton] at h
    simp only [mem_range] at hj
    unfold f
    rw [hg (n-j,j) (by simp only; omega),mul_zero,mul_zero]
  rw [hs,amp_eq n b he,(ends_symm n b he).1,(ends_symm n b he).2]
  simp only [f,Nat.sub_zero,Nat.sub_self,pow_zero,one_mul]
  ring

theorem short_interior {g : Index → ℂ} (hg : clean g) (n : ℕ) (hn : 3 ≤ n) (hl : n ≤ 4)
    (b : ℕ) (hb : b ∈ range (n+1)) (i : Index) (hi : i ∈ box (n-b) b)
    (h₀ : i ≠ (0,0)) (h₁ : i ≠ (n-b,b)) :
    square (turn g) (n-b) b i = 0 := by
  apply square_low hg _ _ (by simp only [mem_range] at hb; omega)
  refine mem_filter.mpr ⟨hi,?_⟩
  simp only [box,mem_product,mem_range_succ_iff] at hi
  simp only [ne_eq,Prod.ext_iff] at h₀ h₁
  simp only [mem_range] at hb
  omega

end Strichartz.Free.Stability.Hermite.Four
