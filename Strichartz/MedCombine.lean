module

public import Strichartz.MedColumn
import all Strichartz.MedColumn
public import Strichartz.MedGrids
import all Strichartz.MedGrids
public import Strichartz.MedData
import all Strichartz.MedData

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Both branches of the executable test imply the same weighted
projection estimate for arbitrary supported coefficients. -/
namespace Strichartz.Med
open Finset Free.Stability.Hermite
open scoped Classical

theorem bin_eq (k l : ℕ) : bin k = bin l := by
  have hc := (binC k).trans (binC l).symm
  have hk : (bin k).K = (bin l).K := by
    funext d i r
    exact Int.cast_injective (α:=ℝ) ((binK k d i r).trans (binK l d i r).symm)
  exact congrArg₂ Bin.mk hc hk

variable (r : Row) (a b : ℕ)

def costInt := W (exportData r) (line r.l r.lo) (line r.l r.hi) a b (fee r a b)

theorem Wedge (i : Index) (h : endRow a b i) :
    costInt r a b i.1 i.2 = fee r a b := by
  rcases h with rfl|rfl <;> simp [costInt,W]

theorem Winterior (hr : r.check = true) (i : Index) (h : interiorRow a b i) :
    (costInt r a b i.1 i.2:ℝ) ≤ (1+r.interior i (other a b i)) * mass := by
  have he : ¬(i.1=0 ∧ i.2=0 ∨ i.1=a ∧ i.2=b) := by
    simpa only [endRow,Prod.ext_iff] using h.1
  rw [costInt,W,if_neg he,if_pos (show valid i.1 i.2 ∧ valid (a-i.1) (b-i.2)
    from h.2),export_read _ hr,export_read _ hr]
  exact wInt_le r i (other a b i)

theorem covered (hr : r.check = true) (ht : tests a b (costInt r a b) = true)
    (f : Index → ℂ) (hf : supported f) (i : Index) (hi : i ∈ box a b) :
    Free.Stability.Hermite.square f a b i = 0 ∨
    (mass:ℝ) ≤ delta (costInt r a b i.1 i.2) * r.diagWeight a b i := by
  by_cases hi' : endRow a b i ∨ interiorRow a b i
  · right
    have h : 0 < costInt r a b i.1 i.2 := by
      simp only [tests,List.all_eq_true,List.mem_range,decide_eq_true_eq] at ht
      simp only [box,mem_product,mem_range] at hi
      refine ht _ hi.1 _ hi.2 ?_
      rcases hi' with j|j
      · rcases j with rfl|rfl <;> simp
      exact .inr (.inr j.2)
    have he : (costInt r a b i.1 i.2:ℝ) ≤ r.diagWeight a b i * mass := by
      rw [Row.diagWeight]
      split
      · next he => rw [Wedge r a b i he]; exact fee_le r a b
      · next he => exact Winterior r a b hr i (hi'.resolve_left he)
    have hv := mul_le_mul_of_nonneg_left he
      (Nat.cast_nonneg (α:=ℝ) (delta (costInt r a b i.1 i.2)))
    apply le_of_mul_le_mul_right _ (by norm_num [mass] : 0 < (mass:ℝ))
    linarith only [delta_le _ h,hv]
  exact .inl (retained a b f hf i hi (fun h => hi' (.inl h)) (fun h => hi' (.inr h)))

theorem central_sound (N : ℕ) (hr : r.check = true) (hl : 15 ≤ a+b)
    (h : central (bin N) (exportData r) a b = true) : r.Rect a b := by
  let w := costInt r a b
  have he : tests a b w = true ∧
      (col (bin N) a b (fee r a b) w = true ∨ matrix (bin N) a b w = true) := by
    simp only [central,export_read r hr,binC,store_eq,Bool.and_eq_true,Bool.or_eq_true] at h
    exact h
  rcases he with ⟨ht,hc|hm⟩
  · have hn : (a,b) ≠ (0,0) := by simp;omega
    have hs := col_bound r N a b _ w hl hc (fee_le r a b) (fun i _ hi => Winterior r a b hr i hi)
    exact r.column_test a b hn (r.scalar_implies_column a b hn hs)
  intro f hf
  exact Medium.complex_bound a b (by norm_num [mass]) (fun _ => Nat.cast_nonneg _)
    (matrix_sound N a b w hm) _ _ (covered r a b hr ht f hf)

end Strichartz.Med
