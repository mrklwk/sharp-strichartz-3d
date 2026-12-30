module

public import Strichartz.BasisColumn
import all Strichartz.BasisColumn

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! An inversion formula on each rectangular block. It applies to arbitrary
ordered pairs and uses the rows of both Krawtchouk rotations. -/
noncomputable section
open Finset
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Stability.Hermite
open ProductL2

private theorem R_rows (n i j : ℕ) (hi : i ≤ n) (hj : j ≤ n) :
    ∑ k ∈ range (n+1), R n i k * R n j k = if i=j then 1 else 0 := by
  rw [← Fin.sum_univ_eq_sum_range]
  simpa only [Fin.ext_iff] using Gauss.Signed.Angular.rows n ⟨i,by omega⟩ ⟨j,by omega⟩

theorem W_rows {t i j : Index} (hi : i ∈ box t.1 t.2) (hj : j ∈ box t.1 t.2) :
    ∑ k ∈ box t.1 t.2, W t i k * W t j k = if i=j then 1 else 0 := by
  simp only [box,mem_product,mem_range_succ_iff] at hi hj
  rw [box,sum_product]
  have h (k l : ℕ) : W t i (k,l) * W t j (k,l) =
      (R t.1 i.1 k * R t.1 j.1 k) * (R t.2 i.2 l * R t.2 j.2 l) := by unfold W; ring
  simp_rw [h,← mul_sum,← sum_mul]
  rw [R_rows _ _ _ hi.1 hj.1,R_rows _ _ _ hi.2 hj.2]
  by_cases h₁ : i.1 = j.1 <;> by_cases h₂ : i.2 = j.2 <;> simp [Prod.ext_iff,h₁,h₂]

theorem inverse (e : Index → PlaneH) (t i : Index) (hi : i ∈ box t.1 t.2) :
    ∑ k ∈ box t.1 t.2, (W t i k : ℂ) • pairColumn e t k =
      tensor (e i) (e (other t.1 t.2 i)) := by
  simp only [pairColumn,smul_sum,smul_smul,← Complex.ofReal_mul]
  rw [sum_comm]
  simp only [← sum_smul, ← Complex.ofReal_sum]
  rw [sum_eq_single_of_mem i hi]
  · simp [W_rows hi hi]
  · intro j hj hn
    simp [W_rows hi hj,Ne.symm hn]


theorem column_inner (e : Index → PlaneH) (F : PairH) (t k : Index) :
    ⟪pairColumn e t k,F⟫_ℂ =
      ∑ j ∈ box t.1 t.2, (W t j k : ℂ) * pairCoeff e F t j := by
  simp only [pairColumn,sum_inner,inner_smul_left,Complex.conj_ofReal,pairCoeff]

theorem diagonal_only (t : Index) (f : Index → ℂ) :
    ∑ k ∈ box t.1 t.2, (if k.1=k.2 then f k else 0) =
      ∑ r ∈ cols t.1 t.2, f (r,r) := by
  rw [← sum_filter]
  symm
  refine sum_bij (fun r _ => (r,r)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro r hr
    simp only [cols,mem_range_succ_iff,le_min_iff] at hr
    simp [box,hr.1,hr.2]
  · intro r _ s _ he
    exact congrArg Prod.fst he
  · rintro ⟨i,j⟩ h
    simp only [mem_filter,box,mem_product,mem_range_succ_iff] at h
    obtain ⟨⟨h₁,h₂⟩,rfl⟩ := h
    exact ⟨i,by simp [cols,h₁,h₂],rfl⟩


theorem inverse_coeff (e : Index → PlaneH) (F : PairH) (t i : Index) (hi : i ∈ box t.1 t.2) :
    pairCoeff e F t i =
    ∑ k ∈ box t.1 t.2, (W t i k : ℂ) * ⟪pairColumn e t k,F⟫_ℂ := by
  rw [pairCoeff,← inverse e t i hi]
  simp only [sum_inner,inner_smul_left,Complex.conj_ofReal]

theorem projection_coeff {e : Index → PlaneH} (F : PairH) (t i : Index)
    (hi : i ∈ box t.1 t.2)
    (hc : ∀ k ∈ box t.1 t.2, Q (pairColumn e t k) =
      if k.1 = k.2 then 0 else pairColumn e t k) :
    pairCoeff e (Q F) t i = pairCoeff e F t i - removed t (pairCoeff e F t) i := by
  let f := fun k : Index => (W t i k : ℂ) * ⟪pairColumn e t k,F⟫_ℂ
  have hd : removed t (pairCoeff e F t) i =
      ∑ k ∈ box t.1 t.2, (if k.1=k.2 then f k else 0) := by
    rw [diagonal_only]
    simp only [f,column_inner,removed,W,Z]
  rw [inverse_coeff e (Q F) t i hi,inverse_coeff e F t i hi,hd,← sum_sub_distrib]
  apply sum_congr rfl
  intro k hk
  have he : ⟪pairColumn e t k,Q F⟫_ℂ = ⟪Q (pairColumn e t k),F⟫_ℂ :=
    (Submodule.inner_starProjection_left_eq_right _ _ _).symm
  rw [he,hc k hk]
  split <;> simp [f]

end Strichartz.Free.Stability.Hermite
