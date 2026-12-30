module

public import Strichartz.ZonalGram
import all Strichartz.ZonalGram

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Orthogonal accounting of the input masses after the rotation.
Only the radial component of the difference variable is needed. -/
noncomputable section
open Finset Real
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Gauss.Zonal
open Tensor

def prodZ (d n k : ℕ) (p q : Pair) :=
  Z k 0 (minus p) (minus q) * Z (n-k) (d-2*n) (plus p) (plus q)
def prodP (d i : ℕ) (p q : Pair) :=
  P i (minus p) (minus q) * P (d-i) (plus p) (plus q)

variable (T : Finset Pair) (b : Pair → ℂ)
theorem prodZ_nn (d n k : ℕ) : 0 ≤ bracket T b T b (prodZ d n k) :=
  ((gramZ k 0).prod (gramZ _ _) minus plus).nn T b

theorem prodP_nn (d i : ℕ) : 0 ≤ bracket T b T b (prodP d i) :=
  ((gramP i).prod (gramP _) minus plus).nn T b

theorem even_bound (d k : ℕ) (hk : k ≤ d/2) :
    ∑ n ∈ Ico k (d/2+1), bracket T b T b (prodZ d n k) ≤
      bracket T b T b (prodP d (2*k)) := by
  let G := fun j (p q : Pair) =>
    Z j (2*k-2*j) (minus p) (minus q)*P (d-2*k) (plus p) (plus q)
  have hp : prodP d (2*k) = ∑ j ∈ range (k+1), G j := by
    ext p q
    simp only [prodP,G,Finset.sum_apply,← sum_mul]
    rw [expand (2*k),Finset.sum_apply,show 2*k/2=k by omega]
  have hg : G k = ∑ n ∈ Ico k (d/2+1), prodZ d n k := by
    ext p q
    simp only [G,Nat.sub_self,prodZ,Finset.sum_apply,← mul_sum]
    rw [expand,Finset.sum_apply,sum_Ico_eq_sum_range,show d/2+1-k=(d-2*k)/2+1 by omega]
    congr 1
    apply sum_congr rfl
    intro j _
    rw [Nat.add_sub_cancel_left,show d-2*(k+j) = d-2*k-2*j by omega]
  rw [hp,map_sum,← map_sum,← hg]
  exact single_le_sum (f := fun j => bracket T b T b (G j))
    (fun j _ => ((gramZ j (2*k-2*j)).prod (gramP _) minus plus).nn T b) (mem_range.mpr (by omega))

theorem evens (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) (d : ℕ) :
    (∑ k ∈ range (d/2+1), f (2*k)) ≤ ∑ i ∈ range (d+1), f i := by
  rw [← sum_image (f := f) (g := fun k => 2*k)
    (by intro i _ j _ h; dsimp at h; omega)]
  apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => hf i)
  intro i hi
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
  rw [mem_range] at *
  omega

theorem input_bound (d : ℕ) :
    (∑ n ∈ range (d/2+1), ∑ k ∈ range (n+1), (1/2:ℝ)^d * bracket T b T b (prodZ d n k)) ≤
      bracket T b T b (pairK d) := by
  have h : pairK d = (1/2:ℝ)^d • ∑ i ∈ range (d+1), prodP d i := by
    ext p q
    rw [pair_rotate,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_apply]
    simp only [Finset.sum_apply,prodP]
  rw [h,map_smul,map_sum,smul_eq_mul]
  simp only [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [sum_comm' (t' := range (d/2+1)) (s' := fun k => Ico k (d/2+1))
    (by simp only [mem_range,mem_Ico]; intros; omega)]
  exact (sum_le_sum fun k hk => even_bound T b d k
    (Nat.le_of_lt_succ (mem_range.mp hk))).trans (evens _ (prodP_nn T b d) d)

end Strichartz.Free.Gauss.Zonal
