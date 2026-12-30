module

public import Strichartz.ZonalCross
import all Strichartz.ZonalCross
public import Strichartz.ZonalRows
import all Strichartz.ZonalRows

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Expressing the signed rotation coefficients as Laguerre overlaps. -/
noncomputable section
open Finset Real
namespace Strichartz.Free.Gauss.Zonal
open Spectrum

theorem norm_weight (k : ℕ) : normSq k 0 = Cost.Radial.weight k := by
  rw [normSq_eq,Nat.add_zero]
  induction k with
  | zero => simp [rise,Cost.Radial.weight]
  | succ k ih =>
    rw [Cost.Radial.weight,← ih,rise,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
    field_simp
    ring

theorem weight_mono : Monotone Cost.Radial.weight := by
  apply monotone_nat_of_le_succ
  intro k
  rw [Cost.Radial.weight]
  exact le_mul_of_one_le_right (Cost.Radial.weight_nn k) ((one_le_div (by positivity)).mpr
    (by linarith))

theorem bin_norm {n j : ℕ} (hj : j ≤ n) (l : ℕ) :
    bin (n+order l) j * normSq (n-j) l = normSq n l * (n.choose j:ℝ) := by
  have h := bin_split (order l) (n := n) (j := j) (k := 0) (by omega)
  rw [Nat.sub_zero,Nat.sub_zero] at h
  unfold normSq
  linear_combination rise (3/2) l * h

theorem beta_norm (n l : ℕ) :
    beta n l * normSq n l * (n.factorial:ℝ)^2 * 16^n = rise (3/2) l := by
  have h := beta_fold n l n le_rfl
  rw [bin_nat le_rfl,Nat.choose_self,Nat.cast_one,Nat.sub_self,beta] at h
  unfold normSq order
  rw [← add_assoc (n:ℝ)]
  linear_combination rise (3/2) l * h

theorem beta_ratio {n k : ℕ} (hk : k ≤ n) (l : ℕ) :
    beta n l * (n.choose k:ℝ)^2 * normSq n l =
    beta k 0 * beta (n-k) l * Cost.Radial.weight k * normSq (n-k) l := by
  have h := beta_norm n l
  have hi := beta_norm k 0
  rw [norm_weight,rise] at hi
  have hj := beta_norm (n-k) l
  rw [← Nat.choose_mul_factorial_mul_factorial hk,Nat.cast_mul,Nat.cast_mul,
    show (16:ℝ)^n=16^k*16^(n-k) by rw [← pow_add,Nat.add_sub_of_le hk]] at h
  apply mul_right_cancel₀ (show (k.factorial:ℝ)^2 * (↑(n-k).factorial:ℝ)^2 *
    16^k*16^(n-k) ≠ 0 by positivity)
  linear_combination h - (beta (n-k) l * normSq (n-k) l * (↑(n-k).factorial:ℝ)^2 * 16^(n-k)) * hi - hj

theorem power_piece (n l j k : ℕ) (hj : j ≤ n) (hk : k ≤ j) :
    (3/5:ℝ)^(2*n+l-2*j)*(1/10:ℝ)^j*16^j*(1/8:ℝ)^k*(-1/40:ℝ)^(j-k)*2^n =
    (3/5:ℝ)^l * ((1-3/5:ℝ)^j*(3/5:ℝ)^(n-j)) *
      ((1-6/5:ℝ)^(j-k)*(6/5:ℝ)^(n-k-(j-k))) := by
  rw [show n-k-(j-k)=n-j by omega,show 2*n+l-2*j=2*(n-j)+l by omega,pow_add,pow_mul]
  have he : (2:ℝ)^n = 2^(n-j) * (2:ℝ)^j := by rw [← pow_add,Nat.sub_add_cancel hj]
  rw [he]
  have hp (x : ℝ) : x^j = x^k * x^(j-k) := by rw [← pow_add,Nat.add_sub_of_le hk]
  rw [hp (1/10),hp 16,hp 2,hp (1-3/5)]
  have ha : ((3/5:ℝ)^2)^(n-j)*2^(n-j) = (3/5:ℝ)^(n-j)*(6/5:ℝ)^(n-j) := by
    rw [← mul_pow,← mul_pow]; norm_num
  have hb (i : ℕ) : (1/10:ℝ)^i * 16^i * (1/8:ℝ)^i * 2^i = (1-3/5:ℝ)^i := by
    simp only [← mul_pow]; norm_num
  have hc (i : ℕ) : (1/10:ℝ)^i * 16^i * (-1/40:ℝ)^i * 2^i = (1-3/5:ℝ)^i*(1-6/5:ℝ)^i := by
    simp only [← mul_pow]; norm_num
  rw [← hb k]
  linear_combination ((3/5:ℝ)^l * ((1/10:ℝ)^k * 16^k * (1/8:ℝ)^k * 2^k)) *
    (((1/10:ℝ)^(j-k) * 16^(j-k) * (-1/40:ℝ)^(j-k) * 2^(j-k))*ha +
       ((3/5:ℝ)^(n-j)*(6/5:ℝ)^(n-j)) * hc (j-k))

theorem piece_scale (n l k j : ℕ) (hj : j ≤ n) (hk : k ≤ j) :
    piece (2*n+l) n j k * (2^n * normSq (n-k) l) =
    (beta n l * (3/5:ℝ)^l * (n.choose k:ℝ)) *
    (scale (order l) (3/5) n j * scale (order l) (6/5) (n-k) (j-k) * normSq (n-j) l) := by
  have h := beta_fold n l j hj
  rw [bin_nat hj,add_assoc (n:ℝ)] at h
  have ht := bin_norm (n := n-k) (j := j-k) (by omega) l
  rw [show n-k-(j-k)=n-j by omega] at ht
  have hc : (n.choose j:ℝ) * j.choose k = (n.choose k:ℝ) * (n-k).choose (j-k) := by
    exact_mod_cast Nat.choose_mul (n := n) hk
  rw [piece,show 2*n+l-2*n=l by omega,← h]
  change _ = _ * (scale _ _ _ _ * scale _ _ _ _ * _)
  calc
    _ = beta n l * bin (n+order l) j * ((n.choose j:ℝ) * j.choose k) * normSq (n-k) l *
        ((3/5:ℝ)^(2*n+l-2*j)*(1/10:ℝ)^j*16^j*(1/8:ℝ)^k*(-1/40:ℝ)^(j-k)*2^n) := by
          unfold order
          field_simp
    _ = _ := by
      rw [power_piece n l j k hj hk,hc]
      unfold scale
      linear_combination -beta n l * bin (n+order l) j * (n.choose k:ℝ) * (3/5:ℝ)^l *
        ((1-3/5:ℝ)^j*(3/5:ℝ)^(n-j)) *
        ((1-6/5:ℝ)^(j-k)*(6/5:ℝ)^(n-k-(j-k))) * ht

theorem amp_scale (n l k : ℕ) (hk : k ≤ n) :
    amp (2*n+l) n k =
      beta n l * (3/5:ℝ)^l * (n.choose k:ℝ) * cross n l k / (2^n * normSq (n-k) l) := by
  rw [eq_div_iff (mul_pos (by positivity) (normSq_pos _ _)).ne',amp,cross_eq n l k hk,
    sum_mul,mul_sum]
  refine sum_congr rfl fun j hj => ?_
  exact piece_scale _ _ _ _ (by have h := mem_Ico.mp hj; omega) (mem_Ico.mp hj).1

theorem rate_eq (n l k : ℕ) (hk : k ≤ n) :
    rate (2*n+l) n k = Cost.Radial.weight k * (18/25:ℝ)^l / normSq n l *
      ((cross n l k)^2 / normSq (n-k) l) := by
  rw [rate,scaleIn,show 2*n+l-2*n=l by omega,amp_scale n l k hk,
    show (18/25:ℝ) = (3/5)^2*2 by norm_num,mul_pow ((3/5:ℝ)^2),
    pow_add (1/2:ℝ),div_pow (1:ℝ) 2 (2*n),div_pow (1:ℝ) 2 l,one_pow,one_pow,Nat.mul_comm 2 n,pow_mul (2:ℝ)]
  have he : ((3/5:ℝ)^2)^l = ((3/5:ℝ)^l)^2 := by rw [← pow_mul,← pow_mul,Nat.mul_comm]
  rw [he]
  have h₀ := normSq_pos n l
  have h₁ := normSq_pos (n-k) l
  have h₂ := beta_pos k 0
  have h₃ := beta_pos (n-k) l
  have h₄ := beta_pos n l
  field_simp
  linear_combination (cross n l k)^2 * beta_ratio hk l

theorem rate_sum_bound (n l : ℕ) :
    rateSum (2*n+l) n ≤ Cost.Radial.weight ((2*n+l)/2) *
      ((18/25:ℝ)^l * (∑ k ∈ range (n+1), (cross n l k)^2 / normSq (n-k) l)) / normSq n l := by
  rw [rateSum,mul_sum,mul_sum,sum_div]
  refine sum_le_sum fun k hk => ?_
  rw [mem_range] at hk
  rw [rate_eq n l k (by omega)]
  have hp := normSq_pos n l
  have hq := normSq_pos (n-k) l
  have hw := weight_mono (show k ≤ (2*n+l)/2 by omega)
  exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ (18/25:ℝ)^l)) hp.le)
    (by positivity : 0 ≤ (cross n l k)^2 / normSq (n-k) l)).trans_eq (by ring)

end Strichartz.Free.Gauss.Zonal
