module

public import Strichartz.SphRadial
import all Strichartz.SphRadial
public import Strichartz.SphProductTrace
import all Strichartz.SphProductTrace

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Integer evaluation of the radial cubic coefficient.
Each radial polynomial has the common denominator reciprocal to its top
coefficient. The radial moments need only one more power of five. -/
open Finset
namespace Strichartz.Free.Gauss.Zonal
open Cost

namespace IntRad

def den (n l : ℕ) : ℕ := Nat.rec 1 (fun i v => v * (4 * ((4*(i+1)+4*l+2)*(i+1)))) n

def fac4 (n : ℕ) : ℕ := Nat.rec 1 (fun i v => v * (4*(i+1))) n

def coeff (a : Index) (i : ℕ) : ℕ := den a.1 a.2 / (fac4 (a.1-i) * den i a.2)

def mom (q : ℕ) : ℕ := Nat.rec 1 (fun i v => v * (6*(2*i+3))) q

def half (a b c : Index) : ℕ := a.1+b.1+c.1+(a.2+b.2+c.2)/2

def loop (n : ℕ) (f : ℕ → ℕ) : ℕ := Nat.rec 0 (fun i v => v + f i) n

/-- Force the shift to a numeral before recursing into a nested sum.
This lets the kernel reuse all terms with the same shift. -/
def eager (n : ℕ) (f : ℕ → ℕ) : ℕ := Nat.rec 0 (fun i _ => f i) (n+1)

def signedMoment (m l h ε : ℕ) : ℕ :=
  if l%2 = 0 then (if h%2 = ε then mom (m-h) * 5^h else 0) else 0

def part (a b c : Index) (ε : ℕ) : ℕ :=
    loop (a.1+1) fun i => coeff a i *
      loop (b.1+1) fun j => coeff b j *
        eager (a.1-i+(b.1-j)) fun p =>
          loop (c.1+1) fun k => coeff c k *
            eager (p+(c.1-k)) fun h => signedMoment (half a b c) (a.2+b.2+c.2) h ε

end IntRad
open IntRad

def fastRad (a b c : Index) : ℕ :=
  let u := part a b c 0
  let v := part a b c 1
  (u-v)+(v-u)

def fastDen (a b c : Index) : ℕ :=
  den a.1 a.2 * den b.1 b.2 * den c.1 c.2 * 5^half a b c

namespace IntRad

private theorem den_succ (n l : ℕ) :
    den (n+1) l = den n l * (4 * ((4*(n+1)+4*l+2)*(n+1))) := rfl

theorem den_pos (n l : ℕ) : 0 < den n l := by
  induction n with
  | zero => exact Nat.one_pos
  | succ n ih => rw [den_succ]; positivity

theorem den_beta (n l : ℕ) : beta n l = 1 / (den n l : ℝ) := by
  induction n with
  | zero => simp [den,beta]
  | succ n ih =>
    rw [beta,ih,den_succ,← div_mul_eq_div_div]
    unfold eig
    push_cast
    ring

private theorem fac4_eq (n : ℕ) : fac4 n = 4^n * n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change fac4 n * (4*(n+1)) = _
    rw [ih,pow_succ,Nat.factorial_succ]
    ring

private def rise (n l : ℕ) := ∏ i ∈ range n, (4*(i+1)+4*l+2)

private theorem den_eq (n l : ℕ) : den n l = fac4 n * rise n l := by
  induction n with
  | zero => simp [den,rise,fac4]
  | succ n ih =>
    rw [den_succ,ih,show fac4 (n+1) = fac4 n * (4*(n+1)) by rfl,
      show rise (n+1) l = rise n l * (4*(n+1)+4*l+2) by rw [rise,prod_range_succ]; rfl]
    ring

private theorem fac4_dvd (n i : ℕ) (hi : i ≤ n) : fac4 (n-i) * fac4 i ∣ fac4 n := by
  simp only [fac4_eq]
  refine ⟨n.choose i,?_⟩
  conv_lhs =>
    rw [← Nat.choose_mul_factorial_mul_factorial hi,
      show 4^n = (4:ℕ)^(n-i)*4^i by rw [← pow_add,Nat.sub_add_cancel hi]]
  ring

private theorem coeff_dvd (a : Index) (i : ℕ) (hi : i ≤ a.1) :
    fac4 (a.1-i)*den i a.2 ∣ den a.1 a.2 := by
  rw [den_eq,den_eq,← mul_assoc]
  apply Nat.mul_dvd_mul (fac4_dvd _ _ hi)
  exact Finset.prod_dvd_prod_of_subset _ _ (fun i => 4*(i+1)+4*a.2+2) (Finset.range_mono hi)

private theorem radial_cast (a : Index) (i : ℕ) (hi : i ≤ a.1) :
    (radialQ a i:ℝ) = (-1:ℝ)^(a.1-i) * (coeff a i:ℝ) / (den a.1 a.2:ℝ) := by
  have hd := den_pos a.1 a.2
  have he := den_pos i a.2
  rw [radialQ,coeff,Nat.cast_div_charZero (coeff_dvd _ _ hi),fac4_eq]
  push_cast
  rw [RatTest.scale_real,den_beta,div_pow]
  field_simp

private theorem mom_eq (q : ℕ) :
    mom q * q.factorial = 3^q * (2*q+1).factorial := by
  induction q with
  | zero => rfl
  | succ q ih =>
    change mom q * (6*(2*q+3)) * _ = _
    rw [Nat.factorial_succ q,show 2*(q+1)+1 = 2*q+1+1+1 by omega,
      Nat.factorial_succ (2*q+1+1),Nat.factorial_succ (2*q+1),pow_succ]
    calc
      _ = (mom q * q.factorial) * (6*(2*q+3)*(q+1)) := by ring
      _ = _ := by rw [ih]; ring

private theorem moment_cast (m h d : ℕ) (he : d%2 = 0) (hm : d/2 + h = m) :
    (momentQ d:ℝ) * 5^m = ↑(mom (m-h) * 5^h : ℕ) := by
  rw [momentQ,if_pos he,← hm,Nat.add_sub_cancel]
  push_cast
  rw [div_pow,pow_add (5:ℝ)]
  have hx := congrArg (Nat.cast (R := ℝ)) (mom_eq (d/2))
  push_cast at hx
  rw [show 2*(d/2)+1 = d+1 by omega] at hx
  field_simp
  linear_combination -hx

private theorem signed_cast (m l h d : ℕ) (hl : d%2 = l%2) (hm : d/2 + h = m) :
    (signedMoment m l h 0:ℝ) - (signedMoment m l h 1:ℝ) =
      (-1:ℝ)^h * ((momentQ d:ℝ) * 5^m) := by
  unfold signedMoment
  by_cases he : l%2 = 0
  · rw [if_pos he,if_pos he,moment_cast _ _ _ (hl.trans he) hm,neg_one_pow_eq_pow_mod_two]
    rcases Nat.mod_two_eq_zero_or_one h with hh | hh <;> simp [hh]
  · rw [if_neg he,if_neg he,momentQ,if_neg (by omega : d%2 ≠ 0)]
    simp

private theorem loop_sum (n : ℕ) (f : ℕ → ℕ) : loop n f = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [loop]
  | succ n ih =>
    rw [sum_range_succ,← ih]
    rfl

private theorem eager_apply (n : ℕ) (f : ℕ → ℕ) : eager n f = f n := rfl

private theorem part_sub (a b c : Index) :
    (part a b c 0:ℝ) - (part a b c 1:ℝ) = (cubicQ a b c:ℝ) * (fastDen a b c:ℝ) := by
  simp only [part,loop_sum,eager_apply,Nat.cast_sum,Nat.cast_mul,mul_sum,← sum_sub_distrib,
    cubicQ,Rat.cast_sum,Rat.cast_mul,sum_mul]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  apply sum_congr rfl
  intro k hk
  simp only [mem_range] at hi hj hk
  rw [← mul_sub,← mul_sub,← mul_sub,
    signed_cast _ _ _ (2*i+a.2+(2*j+b.2)+(2*k+c.2)) (by omega) (by unfold half; omega),
    radial_cast _ _ (by omega),radial_cast _ _ (by omega),radial_cast _ _ (by omega),
    fastDen,pow_add,pow_add]
  push_cast
  have ha := den_pos a.1 a.2
  have hb := den_pos b.1 b.2
  have hc := den_pos c.1 c.2
  field_simp

private theorem sub_abs_sq (u v : ℕ) :
    ((↑((u-v)+(v-u):ℕ)):ℝ)^2 = ((u:ℝ)-(v:ℝ))^2 := by
  rcases le_total u v with h | h
  · rw [Nat.sub_eq_zero_of_le h,zero_add,Nat.cast_sub h]
    ring
  · rw [Nat.sub_eq_zero_of_le h,add_zero,Nat.cast_sub h]

end IntRad

theorem fastDen_pos (a b c : Index) : 0 < fastDen a b c := by
  have ha := IntRad.den_pos a.1 a.2
  have hb := IntRad.den_pos b.1 b.2
  have hc := IntRad.den_pos c.1 c.2
  unfold fastDen
  positivity

theorem fastRad_sq (a b c : Index) :
    (cubicQ a b c:ℝ)^2 = (fastRad a b c:ℝ)^2 / (fastDen a b c:ℝ)^2 := by
  have hd := fastDen_pos a b c
  rw [fastRad,sub_abs_sq,part_sub,mul_pow]
  field_simp

end Strichartz.Free.Gauss.Zonal
