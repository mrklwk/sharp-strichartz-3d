module

public import Strichartz.LineScalar
import all Strichartz.LineScalar

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The high-degree pure coefficient estimate for the three-coordinate
projection. Only three coefficient identities are needed. -/
noncomputable section
namespace Strichartz.TripleHigh

def energy (n B C X K V W : ℝ) :=
  2*B/n + (4*C+X)/(n*(n-1)) + 4*K/(n*(n-1)*(n-2)) +
    (12*V+4*W)/(n*(n-1)*(n-2)*(n-3))

private theorem dual {n A d r : ℝ} (hd : 0 < d) (hr : 0 < r) (k b : ℝ) :
    6*n^2*A*k*b - k^2*d*A^2/r ≤ 9*n^4*(r*b^2/d) := by
  field_simp
  nlinarith only [sq_nonneg (3*n^2*b*r - k*d*A)]

set_option maxHeartbeats 2200000 in
theorem bound_real {n A b c x d k v w : ℝ} (hn : 19 ≤ n)
    (h₁ : n*A = b+2*c-x) (h₂ : 3*d = (n-1)*b+k-x)
    (h₃ : 2*w-3*v = (n-2)*(c-x)-3*d+2*k) :
    2/3*A^2 ≤ energy n (b^2) (c^2) (x^2) (k^2) (v^2) (w^2) := by
  have e : 2*n^2*A = (3*n-1)*b+(3*n+2)*c-(n+3)*x-k-3*v+2*w := by
    linarith only [h₁,h₂,h₃,congrArg (fun u : ℝ => n*u) h₁]
  have hn₀ : 0 < n := by linarith only [hn]
  have hn₁ : 0 < n-1 := by linarith only [hn]
  have hn₂ : 0 < n-2 := by linarith only [hn]
  have hn₃ : 0 < n-3 := by linarith only [hn]
  have h₀ : n/2*(10*n^3+33*n-39) ≤ 6*n^4 := by
    linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hn 2)
      (sq_nonneg n),hn₀,sq_nonneg n]
  apply le_of_mul_le_mul_left _ (show 0 < 9*n^4 by positivity)
  simp only [energy,div_eq_mul_inv]
  have eq := congrArg (fun u : ℝ => 6*n^2*A*u) e
  have a := dual (n:=n) (A:=A) hn₀ (by norm_num : (0:ℝ)<2) (3*n-1) b
  have b' := dual (n:=n) (A:=A) (mul_pos hn₀ hn₁) (by norm_num : (0:ℝ)<4) (3*n+2) c
  have c' := dual (n:=n) (A:=A) (mul_pos hn₀ hn₁) (by norm_num : (0:ℝ)<1) (-(n+3)) x
  have d' := dual (n:=n) (A:=A) (mul_pos (mul_pos hn₀ hn₁) hn₂) (by norm_num : (0:ℝ)<4) (-1) k
  have e' := dual (n:=n) (A:=A) (mul_pos (mul_pos (mul_pos hn₀ hn₁) hn₂) hn₃) (by norm_num : (0:ℝ)<12) (-3) v
  have f' := dual (n:=n) (A:=A) (mul_pos (mul_pos (mul_pos hn₀ hn₁) hn₂) hn₃) (by norm_num : (0:ℝ)<4) 2 w
  simp only [div_eq_mul_inv] at a b' c' d' e' f'
  linarith only [a,b',c',d',e',f',eq,mul_le_mul_of_nonneg_right h₀ (sq_nonneg A)]


theorem bound {n : ℝ} {A b c x d k v w : ℂ} (hn : 19 ≤ n)
    (h₁ : (n:ℂ)*A = b+2*c-x) (h₂ : 3*d = ((n:ℂ)-1)*b+k-x)
    (h₃ : 2*w-3*v = ((n:ℂ)-2)*(c-x)-3*d+2*k) :
    2/3*‖A‖^2 ≤ energy n (‖b‖^2) (‖c‖^2) (‖x‖^2) (‖k‖^2) (‖v‖^2) (‖w‖^2) := by
  have h₁r := congrArg Complex.re h₁
  have h₂r := congrArg Complex.re h₂
  have h₃r := congrArg Complex.re h₃
  have h₁i := congrArg Complex.im h₁
  have h₂i := congrArg Complex.im h₂
  have h₃i := congrArg Complex.im h₃
  norm_num [Complex.mul_re,Complex.mul_im] at h₁r h₂r h₃r h₁i h₂i h₃i
  have hr := bound_real hn h₁r h₂r h₃r
  have hi := bound_real hn h₁i h₂i h₃i
  simp only [energy,Complex.sq_norm,Complex.normSq_apply,div_eq_mul_inv] at hr hi ⊢
  linarith only [hr,hi]

end Strichartz.TripleHigh
