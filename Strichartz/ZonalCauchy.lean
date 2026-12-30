module

public import Strichartz.ZonalPair
import all Strichartz.ZonalPair

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Scalar bounds on each angular component imply bounds on
the full cubic operator in each output degree. -/
noncomputable section
open Finset Real
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Gauss.Zonal
open Tensor Cubic

theorem cs (I : Finset ℕ) (a b c : ℕ → ℝ)
    (hb : ∀ i, 0 ≤ b i) (hc : ∀ i, 0 ≤ c i)
    (h : ∀ i ∈ I, (a i)^2 ≤ b i*c i) :
    (∑ i ∈ I, a i)^2 ≤ (∑ i ∈ I, b i)*(∑ i ∈ I, c i) := by
  have h₁ : |∑ i ∈ I, a i| ≤ √(∑ i ∈ I, b i)*√(∑ i ∈ I, c i) := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans (sum_sqrt_mul_sqrt_le I hb hc))
    intro i hi
    rw [← sqrt_mul (hb i),← sqrt_sq_eq_abs]
    exact sqrt_le_sqrt (h i hi)
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) h₁ 2
  rwa [sq_abs,mul_pow,sq_sqrt (sum_nonneg fun i _ => hb i),
    sq_sqrt (sum_nonneg fun i _ => hc i)] at h₂

def scaleIn (d n k : ℕ) := (1/2:ℝ)^d * (beta k 0 * beta (n-k) (d-2*n))
def rate (d n k : ℕ) :=
  (amp d n k)^2 / (beta n (d-2*n) * scaleIn d n k)
def rateSum (d n : ℕ) := ∑ k ∈ range (n+1), rate d n k

theorem scaleIn_pos (d n k : ℕ) : 0 < scaleIn d n k :=
  mul_pos (by positivity) (mul_pos (beta_pos _ _) (beta_pos _ _))

theorem rate_nn (d n k : ℕ) : 0 ≤ rate d n k :=
  div_nonneg (sq_nonneg _) (mul_pos (beta_pos _ _) (scaleIn_pos _ _ _)).le

def outH (d n : ℕ) (x y : R3) := R x^n*R y^n*harmonic (d-2*n) x y

def inH (d n k : ℕ) (p q : Pair) :=
  (R (plus p)^(n-k)*R (minus p)^k)*(R (plus q)^(n-k)*R (minus q)^k)*
    harmonic (d-2*n) (plus p) (plus q)

theorem out_eq (d n : ℕ) : Z n (d-2*n) = beta n (d-2*n) • outH d n := by
  ext x y
  simp only [Pi.smul_apply,smul_eq_mul,Z_apply,outH]
  ring

theorem in_eq (d n k : ℕ) : (1/2:ℝ)^d • prodZ d n k = scaleIn d n k • inH d n k := by
  have hz (x y : R3) : harmonic 0 x y = 1 := by
    rw [rec_harmonic]
    simp [P,g]
  ext p q
  simp only [Pi.smul_apply,smul_eq_mul,prodZ,Z_apply,hz,inH,scaleIn]
  ring

variable (S : Finset R3) (a : R3 → ℂ) (T : Finset Pair) (b : Pair → ℂ)

theorem unit_mix (d n k : ℕ) :
    (amp d n k * bracket S a T b (mix d n k))^2 ≤
    rate d n k * bracket S a S a (Z n (d-2*n)) *
      ((1/2:ℝ)^d * bracket T b T b (prodZ d n k)) := by
  have h : (bracket S a T b (mix d n k))^2 ≤
      bracket S a S a (outH d n) * bracket T b T b (inH d n k) :=
    (gramH (d-2*n)).bound S a T b id plus (fun x => R x^n)
      (fun p => R (plus p)^(n-k)*R (minus p)^k)
  have hi : (1/2:ℝ)^d * bracket T b T b (prodZ d n k) =
      scaleIn d n k * bracket T b T b (inH d n k) := by
    simpa only [map_smul,smul_eq_mul] using congrArg (bracket T b T b) (in_eq d n k)
  rw [hi,out_eq,map_smul,smul_eq_mul,mul_pow,rate]
  refine (mul_le_mul_of_nonneg_left h (sq_nonneg (amp d n k))).trans_eq ?_
  have hp := beta_pos n (d-2*n)
  have hg := scaleIn_pos d n k
  field_simp

theorem inner_mix (d n : ℕ) :
    (∑ k ∈ range (n+1), amp d n k * bracket S a T b (mix d n k))^2 ≤
    (rateSum d n * bracket S a S a (Z n (d-2*n))) *
      ∑ k ∈ range (n+1), (1/2:ℝ)^d * bracket T b T b (prodZ d n k) := by
  rw [rateSum,sum_mul]
  exact cs _ _ _ _ (fun k => mul_nonneg (rate_nn _ _ _) ((gramZ _ _).nn _ _))
    (fun k => mul_nonneg (by positivity) (prodZ_nn _ _ _ _ _))
    (fun k _ => unit_mix S a T b d n k)

theorem degree_bound (d : ℕ) (C : ℝ) (hc : 0 ≤ C)
    (h : ∀ n ≤ d/2, rateSum d n ≤ C) :
    (bracket S a T b (fun r p => block r p.1 p.2 d))^2 ≤
      C * bracket S a S a (P d) * bracket T b T b (pairK d) := by
  have he : (fun (r : R3) (p : Pair) => block r p.1 p.2 d) =
      ∑ n ∈ range (d/2+1), ∑ k ∈ range (n+1), amp d n k • mix d n k := by
    ext r p
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mix_block]
  have hp : P d = ∑ n ∈ range (d/2+1), Z n (d-2*n) := by
    ext r
    rw [Finset.sum_apply,expand]
  rw [he]
  simp only [map_sum,map_smul,smul_eq_mul]
  have hn (n : ℕ) : 0 ≤ ∑ k ∈ range (n+1), (1/2:ℝ)^d * bracket T b T b (prodZ d n k) :=
    sum_nonneg fun k _ => mul_nonneg (by positivity) (prodZ_nn _ _ _ _ _)
  have ho (n : ℕ) := (gramZ n (d-2*n)).nn S a
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (input_bound T b d)
    (mul_nonneg hc ((gramP _).nn _ _)))
  rw [hp,map_sum,mul_sum _ _ C]
  apply cs _ _ _ _ (fun n => mul_nonneg hc (ho n)) hn
  intro n hn'
  exact (inner_mix S a T b d n).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (h n (Nat.le_of_lt_succ (mem_range.mp hn'))) (ho n)) (hn n))

end Strichartz.Free.Gauss.Zonal
