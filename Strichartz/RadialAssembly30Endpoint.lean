module

public import Strichartz.RadialAssembly30Time
import all Strichartz.RadialAssembly30Time

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Exact interface from the three centered polynomial tests to the original
endpoint inequalities, including all chord and root replacements. -/
noncomputable section
open Real
namespace Strichartz.ArcBounds

def checkValues (mode : Fin 4) (t J B X : ℝ) : List ℝ :=
  match mode.val with
  | 0 => [-J+B*lo t-X/2,-J+B*hi-X/2]
  | 1 => [(-J+B*lo t)*(2*t^2*(1+t^2))-X*(lo t+3/2*t^4),
      (-J+B*hi)*(2*t^2*(1+t^2))-X*(hi+3/2*t^4)]
  | 2 => [(-J+B*lo t)*(9*t^2)-X*(7*lo t),(-J+B*hi)*(9*t^2)-X*(7*hi)]
  | _ => [(-J+B*lo t)*(9*t^2)-X*(7*lo t),
      (-J+B*hi)*(2*t^2*(1+t^2))-X*(hi+3/2*t^4),
      -J*(10+28*t^2)+27*B*t^4-21*X*t^2]

theorem checks_of_values {mode : Fin 4} {t J B X : ℝ}
    (h : ∀v∈checkValues mode t J B X,0<v) : Checks t J B X := by
  fin_cases mode
  · simp only [checkValues,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] at h
    exact Or.inl (by simpa [halfSign,div_eq_mul_inv] using h)
  · simp only [checkValues,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] at h
    exact Or.inr (Or.inl h)
  · simp only [checkValues,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] at h
    exact Or.inr (Or.inr (Or.inl h))
  · simp only [checkValues,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] at h
    exact Or.inr (Or.inr (Or.inr h))

end Strichartz.ArcBounds
namespace Strichartz.Free.TwoArcs.TimeRow
open ArcBounds

theorem endpoint_checks_from_bounds (r : TimeRow) (P Q : ArcBounds.Profile)
    {t t₁ c Z y k S I₁ I₂ J₁ J₂ E₁ E₂ : ℝ}
    (hC : 0≤(1-r.a)^2+r.β) (hA : 0≤r.amp t)
    (ht : 0≤t) (htu : t≤281/500) (hc : 0≤c) (hc1 : c≤1)
    (hZ : 0<Z) (hZ3 : Z^3=1+c^2) (hy : 0≤y) (hy3 : y^3=1+t^2)
    (hk : 0≤k) (hS : sumLimit t₁≤S)
    (hI₁ : I₁≤P.I 0 lineMax) (hI₂ : I₂≤Q.I (planeMin t₁) planeMax)
    (hJ₁ : P.J 0 lineMax≤J₁) (hJ₂ : Q.J (planeMin t₁) planeMax≤J₂)
    (hzero : Checks t (r.adjustedJ c Z t k S I₁ I₂ E₁ E₂) (r.adjustedD t J₂) (r.X t))
    (hedge : Checks t (r.adjustedJ c Z t k S I₁ I₂ E₁ E₂-r.adjustedL t J₁*(104/1000))
      (r.adjustedD t J₂) (r.X t)) :
    Checks t (intercept P Q t₁ ((r.data t).base t y) ((r.data t).amp t) (k*sumLimit t₁-E₁-E₂))
      (planarCoeff Q t₁ ((r.data t).plane t) ((r.data t).amp t)) ((r.data t).mixed t) ∧
    Checks t (intercept P Q t₁ ((r.data t).base t y) ((r.data t).amp t) (k*sumLimit t₁-E₁-E₂)-
      lineCoeff P ((r.data t).sixth t) ((r.data t).tenth t) ((r.data t).amp t)*(104/1000))
      (planarCoeff Q t₁ ((r.data t).plane t) ((r.data t).amp t)) ((r.data t).mixed t) := by
  have hbase := r.data_base_le hC ht (by linarith) hc hc1 hZ hZ3 hy hy3
  have hJs : intercept P Q t₁ ((r.data t).base t y) ((r.data t).amp t)
      (k*sumLimit t₁-E₁-E₂)≤r.adjustedJ c Z t k S I₁ I₂ E₁ E₂ := by
    have hsum := mul_le_mul_of_nonneg_left hS hk
    have hsum' : k*sumLimit t₁-E₁-E₂-P.I 0 lineMax-Q.I (planeMin t₁) planeMax≤
        k*S-I₁-I₂-E₁-E₂ := by linarith only [hsum,hI₁,hI₂]
    have hh := mul_le_mul_of_nonneg_left hsum' hA
    rw [r.data_amp]
    unfold intercept adjustedJ
    linarith only [hbase,hh]
  have hDs : r.adjustedD t J₂≤planarCoeff Q t₁ ((r.data t).plane t) ((r.data t).amp t) := by
    rw [r.planarCoeff_eq]
    unfold adjustedD
    exact sub_le_sub le_rfl (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hJ₂ (by norm_num)) hA)
  have hLs : r.adjustedL t J₁≤lineCoeff P ((r.data t).sixth t) ((r.data t).tenth t) ((r.data t).amp t) := by
    rw [r.lineCoeff_eq]
    unfold adjustedL
    have hh := mul_le_mul_of_nonneg_left hJ₁ hA
    linarith only [hh]
  have hlo := lo_nonneg_radial ht htu
  rw [r.data_mixed]
  refine ⟨Checks.mono hlo hJs hDs le_rfl hzero,Checks.mono hlo ?_ hDs le_rfl hedge⟩
  nlinarith only [hJs,hLs]

end Strichartz.Free.TwoArcs.TimeRow
