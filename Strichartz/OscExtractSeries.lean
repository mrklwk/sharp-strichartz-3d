module

public import Strichartz.OscExtractDefs
import all Strichartz.OscExtractDefs

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-!
# Bivariate coefficient extraction

The sums converge absolutely at every pair of complex arguments.
Multiplication by exp(m x y) shifts both indices equally. The finite
convolution formula follows by regrouping a single three-index series.
-/
noncomputable section
open Finset
namespace Strichartz.Free.Gauss.Signed.Coordinates.Extraction

def Represents (f : ℕ → ℕ → ℂ) (F : ℂ → ℂ → ℂ) : Prop :=
  ∀ x y, HasSum (fun i : ℕ × ℕ => f i.1 i.2 * x^i.1 * y^i.2) (F x y)

def fac (m : ℂ) (i : ℕ) := m^i / (i.factorial:ℂ)

private theorem series_exp (m : ℂ) : HasSum (fac m) (Complex.exp m) := by
  rw [Complex.exp_eq_exp_ℂ]
  exact NormedSpace.expSeries_div_hasSum_exp m

private theorem prod_sum {ι κ : Type} {f : ι → ℂ} {g : κ → ℂ} {a b : ℂ}
    (hf : HasSum f a) (hg : HasSum g b) :
    HasSum (fun k : ι × κ => f k.1 * g k.2) (a*b) :=
  hf.mul hg (summable_mul_of_summable_norm hf.summable.norm hg.summable.norm)

private def countEquiv : (Σ t : ℕ × ℕ, ↥(range (min t.1 t.2 + 1))) ≃ (ℕ × ℕ) × ℕ where
  toFun t := ((t.1.1 - t.2.val,t.1.2 - t.2.val),t.2.val)
  invFun a := ⟨(a.1.1 + a.2,a.1.2 + a.2),a.2,by simp⟩
  left_inv := by
    rintro ⟨⟨i,j⟩,⟨k,hk⟩⟩
    obtain ⟨hi,hj⟩ := le_min_iff.mp (mem_range_succ_iff.mp hk)
    apply Sigma.ext
    · simp [Nat.sub_add_cancel hi,Nat.sub_add_cancel hj]
    · exact (Subtype.heq_iff_coe_eq (by simp [Nat.sub_add_cancel hi,Nat.sub_add_cancel hj])).mpr rfl
  right_inv := by rintro ⟨⟨i,j⟩,k⟩; simp

variable {f g : ℕ → ℕ → ℂ} {F G : ℂ → ℂ → ℂ}

theorem Represents.couple (h : Represents f F) (m : ℂ) :
    Represents (fun i j => ∑ k ∈ range (min i j+1), fac m k * f (i-k) (j-k))
      (fun x y => F x y * Complex.exp (m*x*y)) := by
  intro x y
  apply (countEquiv.hasSum_iff.mpr (prod_sum (h x y) (series_exp (m*x*y)))).sigma
  rintro ⟨i,j⟩
  simp only [sum_mul]
  rw [← sum_coe_sort]
  apply HasSum.congr_fun (hasSum_fintype _)
  rintro ⟨k,hk⟩
  obtain ⟨hi,hj⟩ := le_min_iff.mp (mem_range_succ_iff.mp hk)
  simp only [countEquiv,Function.comp_apply,Equiv.coe_fn_mk,fac,mul_pow]
  rw [show x^i = x^(i-k)*x^k by rw [← pow_add,Nat.sub_add_cancel hi],
      show y^j = y^(j-k)*y^k by rw [← pow_add,Nat.sub_add_cancel hj]]
  ring

theorem exp_pair (c u v C : ℂ) :
    Represents (fun i j => C * (c^(i+j) / ((i.factorial:ℂ) * j.factorial)) * u^i * v^j)
      (fun x y => C * Complex.exp (c*(x*u+y*v))) := by
  intro x y
  dsimp only
  rw [mul_add,Complex.exp_add]
  refine ((prod_sum (series_exp (c*(x*u))) (series_exp (c*(y*v)))).mul_left C).congr_fun ?_
  rintro ⟨i,j⟩
  simp only [fac,mul_pow,pow_add]
  ring

theorem single (i j : ℕ) (c : ℂ) :
    Represents (fun k l => if i=k ∧ j=l then c else 0)
      (fun x y => c*x^i*y^j) := by
  intro x y
  refine (hasSum_ite_eq (i,j) _).congr_fun ?_
  rintro ⟨k,l⟩
  by_cases h : i=k ∧ j=l
  · rcases h with ⟨rfl,rfl⟩; simp
  · simp only [if_neg h,Prod.mk.injEq,if_neg (show ¬(k=i ∧ l=j) from
      fun hh => h ⟨hh.1.symm,hh.2.symm⟩),zero_mul]

theorem finite (s : Finset ℕ) {d : ℕ → ℕ → ℕ → ℂ} {D : ℕ → ℂ → ℂ → ℂ}
    (h : ∀ n ∈ s, Represents (d n) (D n)) :
    Represents (fun i j => ∑ n ∈ s, d n i j) (fun x y => ∑ n ∈ s, D n x y) := by
  intro x y
  simpa only [sum_mul] using hasSum_sum (s := s) fun n hn => h n hn x y

private theorem univ_series {c : ℕ → ℂ} {U : ℂ → ℂ}
    (h : ∀ z : ℂ, HasSum (fun n => c n * z^n) (U z)) :
    HasFPowerSeriesAt U (FormalMultilinearSeries.ofScalars ℂ c) 0 := by
  rw [hasFPowerSeriesAt_iff]
  refine Filter.Eventually.of_forall fun z => ?_
  rw [zero_add]
  refine (h z).congr_fun fun n => ?_
  rw [FormalMultilinearSeries.coeff_ofScalars,smul_eq_mul,mul_comm]

private theorem inner_sum (hf : Represents f F) (y : ℂ) (i : ℕ) :
    Summable (fun j => f i j * y^j) := by
  simpa only [one_pow,mul_one] using (hf 1 y).summable.prod_factor i

private theorem outer_sum (hf : Represents f F) (y x : ℂ) :
    HasSum (fun i => (∑' j, f i j * y^j) * x^i) (F x y) := by
  refine (hf x y).prod_fiberwise fun i => ?_
  exact ((inner_sum hf y i).hasSum.mul_right _).congr_fun fun j => mul_right_comm _ _ _

theorem Represents.unique (hf : Represents f F) (hg : Represents g G) (h : ∀ x y, F x y = G x y)
    (i j : ℕ) : f i j = g i j := by
  have hy (y : ℂ) : (∑' n, f i n * y^n) = ∑' n, g i n * y^n := by
    have ht := (univ_series (outer_sum hf y)).eq_formalMultilinearSeries_of_eventually
      (univ_series (outer_sum hg y)) (.of_forall fun x => h x y)
    exact congrFun (FormalMultilinearSeries.ofScalars_series_injective ℂ ℂ ht) i
  have ht := (univ_series (fun y => (inner_sum hf y i).hasSum)).eq_formalMultilinearSeries_of_eventually
    (univ_series (fun y => (inner_sum hg y i).hasSum)) (.of_forall hy)
  exact congrFun (FormalMultilinearSeries.ofScalars_series_injective ℂ ℂ ht) j

end Strichartz.Free.Gauss.Signed.Coordinates.Extraction
