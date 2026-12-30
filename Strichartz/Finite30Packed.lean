module

public import Strichartz.Finite30Direct
import all Strichartz.Finite30Direct
public import Mathlib.Data.Nat.Digits.Lemmas
import all Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.Data.Nat.Choose.Vandermonde
import all Mathlib.Data.Nat.Choose.Vandermonde

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite30
open Finset Polynomial Free.Stability.Hermite
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
set_option Elab.async false

noncomputable def kpoly (n i : ℕ) : ℤ[X] := (1-X)^i*(1+X)^(n-i)

theorem kpoly_coeff (n i r : ℕ) :
    (kpoly n i).coeff r = krelation choose n i r := by
  apply Int.cast_injective (α:=ℝ)
  have hc : choose = Nat.choose := funext fun n => funext (choose_eq n)
  rw [hc,relation_eq]
  have hm : (kpoly n i).map (Int.castRingHom ℝ) = gen n i := by
    simp [kpoly,gen]
  have h := congrArg (fun p : ℝ[X] => p.coeff r) hm
  simpa only [coeff_map,Int.coe_castRingHom,K] using h

theorem relation_abs_le (n i r : ℕ) (hi : i ≤ n) :
    |krelation choose n i r| ≤ (2:ℤ)^n := by
  have hc : choose = Nat.choose := funext fun n => funext (choose_eq n)
  rw [hc,krelation,sumI_eq]
  calc
    |∑ k ∈ range (r+1), (-1:ℤ)^k * i.choose k * (n-i).choose (r-k)|
        ≤ ∑ k ∈ range (r+1), |(-1:ℤ)^k * i.choose k * (n-i).choose (r-k)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k ∈ range (r+1), (i.choose k:ℤ) * (n-i).choose (r-k) := by
      apply sum_congr rfl
      intro k _
      simp [abs_mul,abs_pow]
    _ = (n.choose r:ℤ) := by
      have h := Nat.add_choose_eq i (n-i) r
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Nat.add_sub_of_le hi] at h
      exact_mod_cast h.symm
    _ ≤ (2:ℤ)^n := by exact_mod_cast Nat.choose_le_two_pow n r

theorem kpoly_degree (n i : ℕ) (hi : i ≤ n) : (kpoly n i).natDegree ≤ n := by
  have hm := natDegree_mul_le (p:=(1-X:ℤ[X])^i) (q:=(1+X:ℤ[X])^(n-i))
  have ha := natDegree_pow_le (p:=(1-X:ℤ[X])) (n:=i)
  have hb := natDegree_pow_le (p:=(1+X:ℤ[X])) (n:=n-i)
  have hna : (1-X:ℤ[X]).natDegree ≤ 1 := by
    simpa using natDegree_sub_le (1:ℤ[X]) X
  have hnb : (1+X:ℤ[X]).natDegree ≤ 1 := by
    simpa using natDegree_add_le (1:ℤ[X]) X
  unfold kpoly
  have hna' := Nat.mul_le_mul_left i hna
  have hnb' := Nat.mul_le_mul_left (n-i) hnb
  simp only [mul_one] at hna' hnb'
  omega

theorem ofDigits_range (B N : ℕ) (d : ℕ → ℕ) :
    Nat.ofDigits B ((List.range N).map d) = ∑ k ∈ range N, d k * B^k := by
  induction N with
  | zero => simp
  | succ N ih =>
    simp [List.range_succ,Nat.ofDigits_append,ih,Finset.sum_range_succ,mul_comm]

theorem digit_of_sum (B N r : ℕ) (d : ℕ → ℕ) (hr : r < N) (hB : 0 < B)
 (hd : ∀ k < N, d k < B) :
 (∑ k ∈ range N, d k * B^k) / B^r % B = d r := by
  rw [← ofDigits_range]
  have hh : ∀ x ∈ (List.range N).map d, x < B := by
    intro x hx
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hx
    exact hd k (List.mem_range.mp hk)
  rw [Nat.ofDigits_div_pow_eq_ofDigits_drop r hB _ hh,
    Nat.ofDigits_mod_eq_head!]
  have he : (((List.range N).map d).drop r).head! = d r := by
    rw [List.head!_eq_head?_getD,List.head?_eq_getElem?]
    simp [hr]
  rw [he,Nat.mod_eq_of_lt (hd r hr)]

def packedWord (n i : ℕ) : ℤ :=
  let B : ℕ := 2^(n+2)
  (1-(B:ℤ))^i*(1+(B:ℤ))^(n-i) +
    (2^n:ℤ)*((B^(n+1)-1)/(B-1):ℕ)

def packedDigit (n i r : ℕ) : ℕ :=
  (krelation choose n i r + (2:ℤ)^n).toNat

theorem digit_nonneg (n i r : ℕ) (hi : i ≤ n) :
    0 ≤ krelation choose n i r + (2:ℤ)^n := by
  have h := (abs_le.mp (relation_abs_le n i r hi)).1
  omega

theorem packedDigit_cast (n i r : ℕ) (hi : i ≤ n) :
    (packedDigit n i r:ℤ) = krelation choose n i r + (2:ℤ)^n :=
  Int.toNat_of_nonneg (digit_nonneg n i r hi)

theorem packedDigit_lt (n i r : ℕ) (hi : i ≤ n) :
    packedDigit n i r < 2^(n+2) := by
  have hh := (abs_le.mp (relation_abs_le n i r hi)).2
  have hz : (0:ℤ) < 2^n := by positivity
  have h : (packedDigit n i r:ℤ) < (2:ℤ)^(n+2) := by
    rw [packedDigit_cast n i r hi,pow_add]
    norm_num
    linarith
  exact_mod_cast h

theorem packedWord_eq (n i : ℕ) (hi : i ≤ n) :
    packedWord n i = (∑ r ∈ range (n+1), packedDigit n i r * (2^(n+2))^r : ℕ) := by
  have hB : 2 ≤ 2^(n+2) := by
    have h : 0 < 2^n := by positivity
    rw [pow_add]
    norm_num
    omega
  have he := Polynomial.eval_eq_sum_range'
    (p:=kpoly n i) (Nat.lt_succ_of_le (kpoly_degree n i hi)) ((2^(n+2):ℕ):ℤ)
  simp only [kpoly,eval_mul,eval_pow,eval_sub,eval_one,eval_X,eval_add] at he
  change _ = ∑ x ∈ range (n+1), (kpoly n i).coeff x * ((2^(n+2):ℕ):ℤ)^x at he
  unfold packedWord
  dsimp only
  rw [he,← Nat.geomSum_eq hB]
  push_cast
  simp only [packedDigit_cast n i _ hi,kpoly_coeff,add_mul,Finset.sum_add_distrib]
  rw [Finset.mul_sum]


def packedK (n i r : ℕ) : ℤ :=
  if i ≤ n then
    if r ≤ n then
      (((packedWord n i).toNat / (2^(n+2))^r) % (2^(n+2)) : ℕ) - (2^n:ℤ)
    else 0
  else krelation choose n i r

theorem packedK_eq (n i r : ℕ) : packedK n i r = krelation choose n i r := by
  unfold packedK
  split_ifs with hi hr
  · rw [packedWord_eq n i hi,Int.toNat_natCast]
    rw [digit_of_sum (2^(n+2)) (n+1) r (packedDigit n i) (by omega)
      (by positivity) (fun k _ => packedDigit_lt n i k hi),packedDigit_cast n i r hi]
    omega
  · rw [← kpoly_coeff]
    exact (coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (kpoly_degree n i hi) (by omega))).symm
  · rfl

def packedBin : Bin := ⟨choose,packedK⟩

theorem packedBin_eq : packedBin = directBin := by
  have h : packedK = krelation choose := funext fun n => funext fun i => funext (packedK_eq n i)
  simp only [packedBin,directBin,h]

def packedCentral (r : Row) (a b : ℕ) : Bool :=
  let w := rowCost r a b
  tests a b w && (col packedBin a b (fee r a b) w || matrix packedBin a b w)

theorem central_packed (r : Row) (hr : r.check = true) (N a b : ℕ) :
    central (bin N) (exportData r) a b = packedCentral r a b := by
  rw [central_direct r hr]
  simp only [directCentral,packedCentral,packedBin_eq]

end Strichartz.Med.Finite30

