module

public import Strichartz.HermiteShift
import all Strichartz.HermiteShift

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The single-column test for a block. Omitted coordinates have
zero reciprocal cost. Only the coefficient at either endpoint has to
agree with its reflected partner. -/
noncomputable section
namespace Strichartz.Free.Stability.Hermite
open Finset
open scoped Classical

def interiorRow (a b : ℕ) (i : Index) :=
  ¬ endRow a b i ∧ 2 ≤ max i.1 i.2 ∧ 2 ≤ max (a-i.1) (b-i.2)

theorem retained (a b : ℕ) (f : Index → ℂ) (hf : supported f) (i : Index) (hi : i ∈ box a b)
    (he : ¬endRow a b i) (hh : ¬interiorRow a b i) : square f a b i = 0 := by
  by_cases h : 2 ≤ max i.1 i.2
  · have hj : other a b i ≠ (0,0) := by
      have hh' : i ≠ (a,b) := fun e => he (.inr e)
      simp only [box,mem_product,mem_range] at hi
      simp only [ne_eq,Prod.ext_iff] at hh'
      simp only [other,ne_eq,Prod.mk.injEq]
      omega
    rw [square,hf _ hj (lt_of_not_ge (fun h' => hh ⟨he,h,h'⟩)),mul_zero]
  rw [square,hf i (fun e => he (.inl e)) (lt_of_not_ge h),zero_mul]

namespace Row
variable (r : Row) (a b : ℕ)

def tariff (i : Index) :=
  if interiorRow a b i then column a b i ^ 2 / r.interior i (other a b i) else 0

def surcharge (u : ℝ) (i : Index) :=
  edge a b i * ((u^2-2*u)*(1-p (a+b) b) + r.z (a,b)) + u^2*r.tariff a b i

def Positive := ∀ i ∈ box a b, interiorRow a b i → 0 < r.interior i (other a b i)

def ColumnTest := r.Positive a b ∧ ∃ u : ℝ,
  2*((u^2-2*u)*(1-p (a+b) b) + r.z (a,b)) +
    u^2*(∑ i ∈ box a b, r.tariff a b i) ≤ 0

theorem surcharge_sum (hn : (a,b) ≠ (0,0)) (u : ℝ) :
    ∑ i ∈ box a b, r.surcharge a b u i =
      2*((u^2-2*u)*(1-p (a+b) b) + r.z (a,b)) +
        u^2*(∑ i ∈ box a b, r.tariff a b i) := by
  have he (i : Index) : edge a b i =
      (if i=(0,0) then 1 else 0) + (if i=(a,b) then 1 else 0) := by
    unfold edge endRow
    split_ifs <;> grind
  have h₀ : (0,0) ∈ box a b := by simp [box]
  have h₁ : (a,b) ∈ box a b := by simp [box]
  simp only [surcharge,sum_add_distrib,← sum_mul,← mul_sum,he,sum_ite_eq',
    if_pos h₀,if_pos h₁,one_add_one_eq_two]

private theorem young (x y u v d : ℝ) (hd : 0 < d) :
    v^2 + 2*(u*x)*(v*y) ≤ (1+d)*v^2 + x^2*(u^2*(y^2/d)) := by
  apply le_of_mul_le_mul_left _ hd
  field_simp
  nlinarith only [sq_nonneg (v*d-u*x*y)]

theorem compare_row (hn : (a,b) ≠ (0,0)) (hp : r.Positive a b) (x u : ℝ)
    (i : Index) (hi : i ∈ box a b) (v : ℝ)
    (he : endRow a b i → v = x) (hv : ¬endRow a b i → ¬interiorRow a b i → v = 0) :
    (v - u*x * edge a b i)^2 + 2*(u*x)*(v * column a b i) -
        (u*x)^2*(edge a b i * column a b i) ≤
      r.diagWeight a b i * v^2 + x^2*r.surcharge a b u i := by
  by_cases hh : endRow a b i
  · have ho : ¬interiorRow a b i := fun h => h.1 hh
    simp only [edge,diagWeight,surcharge,tariff,if_pos hh,if_neg ho,he hh,col_edge a b hn i hh]
    exact le_of_eq (by ring)
  by_cases hh' : interiorRow a b i
  · simpa only [edge,diagWeight,surcharge,tariff,if_neg hh,if_pos hh',
      zero_mul,mul_zero,sub_zero,zero_add] using
      young x (column a b i) u v _ (hp i hi hh')
  simp [edge,diagWeight,surcharge,tariff,hh,hh',hv hh hh']

theorem column_real (hn : (a,b) ≠ (0,0)) (ht : r.ColumnTest a b)
    (v : Index → ℝ) (he : ∀ i, endRow a b i → v i = v (0,0))
    (hv : ∀ i ∈ box a b, ¬endRow a b i → ¬interiorRow a b i → v i = 0) :
    ∑ k ∈ cols a b, adj a b v k ^ 2 ≤ ∑ i ∈ box a b, r.diagWeight a b i * v i ^ 2 := by
  obtain ⟨hp,u,hu⟩ := ht
  have hs := sum_le_sum (s:=box a b) fun i hi =>
    r.compare_row a b hn hp _ u i hi (v i) (he i) (hv i hi)
  rw [sum_add_distrib,← mul_sum,r.surcharge_sum a b hn] at hs
  exact (shifted a b v (u*v (0,0))).trans
    (hs.trans (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hu)))

theorem column_test (hn : (a,b) ≠ (0,0)) (ht : r.ColumnTest a b)
    (f : Index → ℂ) (hf : supported f) :
    projected a b (square f a b) ≤
      ∑ i ∈ box a b, r.diagWeight a b i * ‖square f a b i‖^2 := by
  have he (i : Index) (hi : endRow a b i) : square f a b i = square f a b (0,0) := by
    rcases hi with rfl|rfl
    · rfl
    simp [square,other,mul_comm]
  have hr := r.column_real a b hn ht (fun i => (square f a b i).re)
    (fun i hi => congrArg Complex.re (he i hi))
    (fun i hi h h' => by simp [retained a b f hf i hi h h'])
  have hs := r.column_real a b hn ht (fun i => (square f a b i).im)
    (fun i hi => congrArg Complex.im (he i hi))
    (fun i hi h h' => by simp [retained a b f hf i hi h h'])
  simp only [projected,Complex.sq_norm,Complex.normSq_apply,Complex.re_sum,Complex.im_sum,
    Complex.re_ofReal_mul,Complex.im_ofReal_mul,mul_add,sum_add_distrib]
  simpa only [adj,sq] using add_le_add hr hs

end Row
end Strichartz.Free.Stability.Hermite
