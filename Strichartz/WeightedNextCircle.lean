module

public import Strichartz.PacketCircleSeries
import all Strichartz.PacketCircleSeries
public import Strichartz.SharpGaussPureCircle
import all Strichartz.SharpGaussPureCircle
public import Strichartz.BinomialEnergy
import all Strichartz.BinomialEnergy

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Circle representation of binomial correlations. -/
noncomputable section
open MeasureTheory Real Finset
open scoped ComplexConjugate
namespace Strichartz.BinomialEnergy
open Strichartz.Free.Gauss Strichartz.Lens
set_option maxHeartbeats 1200000

def circlePhase (θ : ℝ) : ℂ := diskPoint θ^2

theorem circlePhase_continuous : Continuous circlePhase :=
  ((continuous_circleMap 0 1).comp continuous_id.neg).pow 2

theorem circlePhase_norm (θ : ℝ) : ‖circlePhase θ‖=1 := by
  simp [circlePhase,diskPoint,norm_pow,norm_circleMap_zero]

theorem circlePhase_mean (n : ℕ) :
    (∫ θ in window, circlePhase θ^n)=(π:ℂ)*(0:ℂ)^n := by
  have h := half_mean (F:=fun t => (t^2)^n) (by fun_prop)
  simp only [neg_sq,zero_pow (by decide : 2≠0)] at h
  unfold circlePhase
  apply mul_left_cancel₀ (show (2:ℂ)≠0 by norm_num)
  rw [two_mul,h,mul_assoc]

private theorem circlePhase_orthogonal_le (j k : ℕ) (h : k≤j) :
    (∫ θ in window, circlePhase θ^j*conj (circlePhase θ)^k)=if j=k then (π:ℂ) else 0 := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  have he (θ:ℝ) : circlePhase θ^(k+d)*conj (circlePhase θ)^k=circlePhase θ^d := by
    have hc : circlePhase θ*conj (circlePhase θ)=1 := by
      rw [Complex.mul_conj,← Complex.sq_norm,circlePhase_norm]
      norm_num
    rw [pow_add,mul_right_comm,← mul_pow,hc,one_pow,one_mul]
  simp_rw [he]
  rw [circlePhase_mean]
  by_cases hd : d=0 <;> simp [hd]

theorem circlePhase_orthogonal (j k : ℕ) :
    (∫ θ in window, circlePhase θ^j*conj (circlePhase θ)^k)=if j=k then (π:ℂ) else 0 := by
  rcases le_total k j with h|h
  · exact circlePhase_orthogonal_le j k h
  · have he := congrArg (conj:ℂ→ℂ) (circlePhase_orthogonal_le k j h)
    erw [← integral_conj (𝕜:=ℂ) (f:=fun θ => circlePhase θ^k*conj (circlePhase θ)^j)] at he
    simpa only [map_mul,map_pow,starRingEnd_self_apply,apply_ite,Complex.conj_ofReal,
      map_zero,mul_comm,eq_comm] using he

def circleBinomial (q : ℝ) (θ : ℝ) : ℂ := (1-q:ℝ)+(q:ℂ)*circlePhase θ

theorem circleBinomial_continuous (q : ℝ) : Continuous (circleBinomial q) := by
  unfold circleBinomial
  exact continuous_const.add (continuous_const.mul circlePhase_continuous)

theorem circleBinomial_norm {q : ℝ} (hq : 0≤q) (hq' : q≤1) (θ : ℝ) :
    ‖circleBinomial q θ‖≤1 := by
  calc
    ‖circleBinomial q θ‖≤‖((1-q:ℝ):ℂ)‖+‖(q:ℂ)*circlePhase θ‖ := norm_add_le _ _
    _ = 1 := by rw [norm_mul,circlePhase_norm,Complex.norm_real,Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.mpr hq'),Real.norm_of_nonneg hq]; ring

theorem circleBinomial_expand (q : ℝ) (n : ℕ) (θ : ℝ) :
    circleBinomial q θ^n=∑ k∈range (n+1), (mass q n k:ℂ)*circlePhase θ^k := by
  unfold circleBinomial
  rw [add_comm,add_pow]
  apply sum_congr rfl
  intro k hk
  simp only [mass,GaussianMoments.basis,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_natCast,mul_pow]
  ring

def crossCorrelation (q : ℝ) (n m : ℕ) :=
  ∑ k∈range (n+1), mass q n k*mass q m k

private theorem term_integrable (q : ℝ) (n m i j : ℕ) :
    IntegrableOn (fun θ => ((mass q n i:ℂ)*(mass q m j:ℂ))*
      (circlePhase θ^i*conj (circlePhase θ)^j)) window := by
  have hc : Continuous (fun θ => ((mass q n i:ℂ)*(mass q m j:ℂ))*
      (circlePhase θ^i*conj (circlePhase θ)^j)) := by
    exact continuous_const.mul ((circlePhase_continuous.pow _).mul
      ((Complex.continuous_conj.comp circlePhase_continuous).pow _))
  exact hc.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self

theorem circleBinomial_cross (q : ℝ) (n m : ℕ) :
    (∫ θ in window, circleBinomial q θ^n*conj (circleBinomial q θ)^m)=
      (π:ℂ)*(crossCorrelation q n m:ℂ) := by
  have he (θ:ℝ) : circleBinomial q θ^n*conj (circleBinomial q θ)^m=
      ∑ i∈range (n+1), ∑ j∈range (m+1),
        ((mass q n i:ℂ)*(mass q m j:ℂ))*(circlePhase θ^i*conj (circlePhase θ)^j) := by
    rw [← map_pow,circleBinomial_expand,circleBinomial_expand,map_sum]
    simp only [map_mul,map_pow,Complex.conj_ofReal]
    rw [sum_mul]
    apply sum_congr rfl
    intro i hi
    rw [mul_sum]
    apply sum_congr rfl
    intro j hj
    ring
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => term_integrable q n m i j)]
  unfold crossCorrelation
  push_cast
  rw [mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [integral_finsetSum _ (fun j _ => term_integrable q n m i j)]
  have ht (j:ℕ) : (∫ θ in window, ((mass q n i:ℂ)*(mass q m j:ℂ))*
      (circlePhase θ^i*conj (circlePhase θ)^j))=
      ((mass q n i:ℂ)*(mass q m j:ℂ))*(if i=j then (π:ℂ) else 0) := by
    erw [integral_const_mul]
    erw [circlePhase_orthogonal]
  simp_rw [ht]
  by_cases him : i≤m
  · rw [sum_eq_single i]
    · simp; ring
    · intro j hj hji
      simp [Ne.symm hji]
    · intro h
      exact (h (mem_range.mpr (Nat.lt_succ_of_le him))).elim
  · have hm : mass q m i=0 := mass_outside q (by omega)
    rw [hm,Complex.ofReal_zero,mul_zero,mul_zero]
    apply sum_eq_zero
    intro j hj
    have hne : i≠j := by have := mem_range.mp hj; omega
    simp [hne]

end Strichartz.BinomialEnergy
