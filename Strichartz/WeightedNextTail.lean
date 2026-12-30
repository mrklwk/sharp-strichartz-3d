module

public import Strichartz.WeightedNextCircle
import all Strichartz.WeightedNextCircle

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Uniform binomial correlation and four-dimensional Laguerre tails. -/
noncomputable section
open MeasureTheory Real Finset
open scoped ComplexConjugate
namespace Strichartz.BinomialEnergy
open Strichartz.Lens
set_option maxHeartbeats 1400000

theorem circleBinomial_product_integrable (q : ℝ) (n m : ℕ) :
    IntegrableOn (fun θ => circleBinomial q θ^n*conj (circleBinomial q θ)^m) window :=
  ((circleBinomial_continuous q).pow n |>.mul
    ((Complex.continuous_conj.comp (circleBinomial_continuous q)).pow m)).integrableOn_Icc.mono_set
      Set.Ioo_subset_Icc_self

theorem circleBinomial_cross_re (q : ℝ) (n m : ℕ) :
    (∫ θ in window, (circleBinomial q θ^n*conj (circleBinomial q θ)^m).re)=π*crossCorrelation q n m := by
  erw [integral_re (circleBinomial_product_integrable q n m)]
  erw [circleBinomial_cross]
  simp

theorem circleBinomial_energy (q : ℝ) (n : ℕ) :
    (∫ θ in window, ‖circleBinomial q θ‖^(2*n))=π*energy q n := by
  have he (θ:ℝ) : (circleBinomial q θ^n*conj (circleBinomial q θ)^n).re=‖circleBinomial q θ‖^(2*n) := by
    rw [← map_pow,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq,norm_pow,← pow_mul,Nat.mul_comm]
  rw [← integral_congr_ae (Filter.Eventually.of_forall he),circleBinomial_cross_re]
  simp only [crossCorrelation,energy,pow_two]

theorem crossCorrelation_tail {q : ℝ} (hq : 0≤q) (hq' : q≤1)
    {n m k : ℕ} (hk : 2*k≤n+m) : crossCorrelation q n m≤energy q k := by
  suffices h : π*crossCorrelation q n m≤π*energy q k by nlinarith only [h,pi_pos]
  rw [← circleBinomial_cross_re,← circleBinomial_energy]
  have hi : IntegrableOn (fun θ => ‖circleBinomial q θ‖^(2*k)) window :=
    ((circleBinomial_continuous q).norm.pow _).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  apply integral_mono (Complex.reCLM.integrable_comp (circleBinomial_product_integrable q n m)) hi
  intro θ
  calc
    (circleBinomial q θ^n*conj (circleBinomial q θ)^m).re≤
        ‖circleBinomial q θ^n*conj (circleBinomial q θ)^m‖ := Complex.re_le_norm _
    _ = ‖circleBinomial q θ‖^(n+m) := by rw [norm_mul,norm_pow,norm_pow,Complex.norm_conj,pow_add]
    _ ≤ ‖circleBinomial q θ‖^(2*k) :=
      pow_le_pow_of_le_one (norm_nonneg _) (circleBinomial_norm hq hq' θ) hk

def fourEigenvalue (q : ℝ) (a j : ℕ) : ℝ :=
  q^j*∑ i∈range (a+1), (a.choose i:ℝ)*((a+j+1).choose i:ℝ)*q^(2*a-2*i)*(1-q)^(2*i)

theorem fourEigenvalue_correlation (q : ℝ) (a j : ℕ) :
    q*fourEigenvalue q a j=crossCorrelation (1-q) a (a+j+1) := by
  unfold fourEigenvalue crossCorrelation
  rw [← mul_assoc,mul_sum]
  apply sum_congr rfl
  intro i hi
  have hia : i≤a := Nat.le_of_lt_succ (mem_range.mp hi)
  simp only [mass,GaussianMoments.basis,sub_sub_cancel]
  have he : (a-i)+(a+j+1-i)=1+j+(2*a-2*i) := by omega
  have hpow : q^(a-i)*q^(a+j+1-i)=q*q^j*q^(2*a-2*i) := by
    rw [← pow_add,he,pow_add,pow_add,pow_one]
  rw [pow_mul (1-q) 2 i]
  have hp : ((1-q)^2)^i=(1-q)^i*(1-q)^i := by rw [← pow_mul,show 2*i=i+i by omega,pow_add]
  rw [hp]
  linear_combination - ((a.choose i:ℝ)*((a+j+1).choose i:ℝ)*(1-q)^i*(1-q)^i)*hpow

theorem complementary_energy_eleven : energy (2/5) 11<9/50 := by
  norm_num [energy,mass,GaussianMoments.basis,sum_range_succ,Nat.choose]

theorem fourEigenvalue_tail {a j : ℕ} (h : 21≤2*a+j) :
    fourEigenvalue (3/5) a j<3/10 := by
  have hh := crossCorrelation_tail (q:=2/5) (by norm_num) (by norm_num)
    (n:=a) (m:=a+j+1) (k:=11) (by omega)
  have he := fourEigenvalue_correlation (3/5) a j
  norm_num at he
  linarith only [hh,he,complementary_energy_eleven]

end Strichartz.BinomialEnergy
