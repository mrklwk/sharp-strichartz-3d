module

public import Strichartz.HermiteTail
import all Strichartz.HermiteTail

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Reindex double sums by the two total angular degrees. -/
noncomputable section
namespace Strichartz.Free.Stability.Hermite
open Finset

def blockEquiv : (Σ t : Index, ↥(box t.1 t.2)) ≃ Index × Index where
  toFun s := (s.2, other s.1.1 s.1.2 s.2)
  invFun x := ⟨(x.1.1+x.2.1,x.1.2+x.2.2),x.1,by simp [box]⟩
  left_inv := by
    rintro ⟨⟨a,b⟩,⟨⟨i,j⟩,h⟩⟩
    simp only [mem_product,box,mem_range] at h
    simp only [other]
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (show i ≤ a by omega)
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (show j ≤ b by omega)
    apply Sigma.ext
    · simp
    · exact (Subtype.heq_iff_coe_eq (by simp)).mpr rfl
  right_inv := by rintro ⟨⟨i,j⟩,⟨u,v⟩⟩; simp [other]

theorem by_total {F : Index × Index → ℝ} {x : ℝ} (hf : HasSum F x) :
    HasSum (fun t : Index => ∑ i ∈ box t.1 t.2, F (i,other t.1 t.2 i)) x := by
  apply (blockEquiv.hasSum_iff.mpr hf).sigma
  intro t
  rw [← sum_coe_sort (box t.1 t.2) (fun i => F (i,other t.1 t.2 i))]
  exact hasSum_fintype _

theorem times {f g : Index → ℝ} {a b : ℝ} (hf : HasSum f a) (hg : HasSum g b) :
    HasSum (fun t : Index × Index => f t.1 * g t.2) (a*b) :=
  hf.mul hg (summable_norm_iff.mp
    ((summable_norm_iff.mpr hf.summable).mul_norm (summable_norm_iff.mpr hg.summable)))

def y (f : Index → ℂ) (i : Index) := if i=(0,0) then (0:ℝ) else ‖f i‖^2

theorem y_nn (f : Index → ℂ) (i : Index) : 0 ≤ y f i := by
  unfold y
  split <;> positivity

def Row.h₀ (r : Row) := (r.diag:ℝ)/10^21

def Row.adjustment (r : Row) (f : Index → ℂ) :=
  ∑ i ∈ box 14 14, (r.h i - r.h₀)*y f i

def Row.corr (r : Row) (f : Index → ℂ) (s : ℝ) :=
  (r.h₀*s + 2*r.adjustment f)*s

def Row.cross (r : Row) (f : Index → ℂ) (t : Index × Index) :=
  (r.h t.1 + r.h t.2 - r.h₀)*y f t.1*y f t.2

theorem Row.correction (r : Row) (f : Index → ℂ) (s : ℝ) (hs : HasSum (y f) s) :
    HasSum (r.cross f) (r.corr f s) := by
  have hadj : HasSum (fun i => (r.h i - r.h₀)*y f i) (r.adjustment f) := by
    apply hasSum_sum_of_ne_finset_zero
    intro i hi
    simp only [box,mem_product,mem_range] at hi
    have hhi : ¬i.1+i.2<8 := by omega
    simp only [h,read,if_neg hhi,h₀]
    split <;> simp
  have hx := ((times hs hs).mul_left r.h₀).add ((times hadj hs).add (times hs hadj))
  convert hx using 1
  · ext t
    unfold cross
    ring
  · unfold corr
    ring

end Strichartz.Free.Stability.Hermite
