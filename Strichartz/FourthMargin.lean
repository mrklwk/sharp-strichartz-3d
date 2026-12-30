module

public import Strichartz.PacketGainLimit
import all Strichartz.PacketGainLimit

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # The quadratic margin available in degrees two and four

The quartic trace estimate and the exact second-degree coefficient
reserve a separate multiple of each even degree. These estimates work
at every cutoff at least four.
-/
noncomputable section
open Real Finset
namespace Strichartz.Free.Gauss.PolynomialTest
open Tensor

def degreeMass (S : Finset R3) (z : R3 → ℂ) (n : ℕ) :=
  G S (fun x => (z x).re) n + G S (fun x => (z x).im) n

variable (S : Finset R3)

theorem exact_two (a : R3 → ℝ) (h : Cancel S a) :
    total S a 2 = 36/100*G S a 2 := by
  have hr : M S a 0 1 = 0 := by simp [M_zero,h.radial]
  norm_num [total,W,G,w,g,sum_range_succ,Nat.factorial,hr]
  ring

theorem refined_four (a : R3 → ℝ) :
    total S a 4 ≤ 3312/10000*G S a 4 + 1344/10000*(M S a 0 2/1920) := by
  norm_num [total,W,G,w,g,sum_range_succ,Nat.factorial]
  linarith only [gain_four S a]

private theorem reserve (a : R3 → ℝ) (h : Cancel S a) (n : ℕ) :
    9/8 * total S a n + (if n = 2 then 409/10000*G S a 2 else 0) +
      (if n = 4 then 733/10000*G S a 4 else 0) ≤
    4459/10000 * G S a n + 756/10000 *
      ((if n = 3 then M S a 1 1/80 else 0) + (if n = 4 then M S a 0 2/960 else 0)) := by
  by_cases h₂ : n = 2
  · subst n
    norm_num [exact_two S a h]
    linarith
  by_cases h₄ : n = 4
  · subst n
    norm_num
    linarith only [refined_four S a]
  have hd := gain_degree S a h n
  have he : 0 ≤ (if n = 3 then M S a 1 1/80 else 0) := by
    split
    · exact div_nonneg (M_nonneg S a 1 1) (by norm_num)
    · exact le_rfl
  simp only [if_neg h₂,if_neg h₄] at hd ⊢
  linarith only [hd,he,G_nonneg S a n]

private theorem sum_reserve (a : R3 → ℝ) (h : Cancel S a) (N : ℕ) (hn : 4 ≤ N) :
    9/8 * (∑ n ∈ range (N+1), total S a n) + 409/10000*G S a 2 + 733/10000*G S a 4 ≤
    4459/10000 * (∑ n ∈ range (N+1), G S a n) +
    756/10000 * (M S a 1 1/80 + M S a 0 2/960) := by
  have hh := sum_le_sum (s := range (N+1)) (fun n _ => reserve S a h n)
  have h₂ : (2 : ℕ) ∈ range (N+1) := mem_range.mpr (by omega)
  have h₃ : (3 : ℕ) ∈ range (N+1) := mem_range.mpr (by omega)
  have h₄ : (4 : ℕ) ∈ range (N+1) := mem_range.mpr (by omega)
  simpa only [sum_add_distrib, ← mul_sum, sum_ite_eq', if_pos h₂, if_pos h₃, if_pos h₄] using hh

variable (z : R3 → ℂ)

theorem degreeMass_nonneg (n : ℕ) : 0 ≤ degreeMass S z n :=
  add_nonneg (G_nonneg S _ n) (G_nonneg S _ n)

theorem even_reserve (N : ℕ) (hn : 4 ≤ N)
    (hr : Cancel S (fun x => (z x).re)) (hi : Cancel S (fun x => (z x).im))
    (hc : column S z ≤ 3/5) :
    409/10000*degreeMass S z 2 + 733/10000*degreeMass S z 4 + 624/100000 ≤
    remainder (mass S z N) (second S z N) := by
  rw [column_eq] at hc
  rw [remainder,second,mass,sum_add_distrib,sum_add_distrib,degreeMass,degreeMass]
  linarith only [sum_reserve S _ hr N hn,sum_reserve S _ hi N hn,hc]

theorem four_margin (hr : Cancel S (fun x => (z x).re)) (hi : Cancel S (fun x => (z x).im))
    (hc : column S z ≤ 3/5) :
    4/100 * (degreeMass S z 2 + degreeMass S z 4) ≤ remainder (mass S z 4) (second S z 4) := by
  linarith only [even_reserve S z 4 le_rfl hr hi hc, degreeMass_nonneg S z 2,degreeMass_nonneg S z 4]

theorem even_sum (N : ℕ) (hn : 4 ≤ N) :
    degreeMass S z 2 + degreeMass S z 4 ≤ mass S z N := by
  have he : ({2,4} : Finset ℕ) ⊆ range (N+1) := by
    intro n h
    simp only [mem_insert,mem_singleton] at h
    exact mem_range.mpr (by omega)
  have h := sum_le_sum_of_subset_of_nonneg (f := degreeMass S z) he
    (fun n _ _ => degreeMass_nonneg S z n)
  simpa only [sum_insert (by decide : (2:ℕ) ∉ ({4} : Finset ℕ)),sum_singleton,
    mass,degreeMass] using h

theorem four_sum : degreeMass S z 2 + degreeMass S z 4 ≤ mass S z 4 :=
  even_sum S z 4 le_rfl

end Strichartz.Free.Gauss.PolynomialTest

namespace Strichartz.Free.Gauss.PolynomialTest
open Tensor

/-- The row-four Cauchy estimate consumes 0.0255 of degree two and
0.0579 of degree four. A rational sum of squares proves the split. -/
theorem fourth_cost {x y B : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hb : B^2 ≤ (5184/10000)^2*x^2*y) :
    (172/1000*B)^2 ≤ (x+y)*(255/10000*x + 579/10000*y)^2 := by
  rw [mul_pow]
  have hs := mul_nonneg hx (sq_nonneg (x-355/100*y))
  have ht := mul_nonneg hy (sq_nonneg (y-282/1000*x))
  linarith only [hs,ht,hb,mul_nonneg (sq_nonneg x) hy,mul_nonneg hx (sq_nonneg y)]

/-- A reduced test for all higher cutoffs. Once the row-four estimate is
available it suffices to control the signed sum of the remaining rows.
The available residual budget is nonnegative even at zero mass. -/
theorem test_after_four (S : Finset R3) (z : R3 → ℂ) (N : ℕ) (hn : 4 ≤ N)
    (hr : Cancel S (fun x => (z x).re)) (hi : Cancel S (fun x => (z x).im))
    (hc : column S z ≤ 3/5)
    (hb : (cubic S z 4)^2 ≤ (5184/10000)^2*(degreeMass S z 2)^2*degreeMass S z 4)
    (ht : (172/1000*(cubic S z N - cubic S z 4))^2 ≤ mass S z N *
      (remainder (mass S z N) (second S z N) -
        (255/10000*degreeMass S z 2+579/10000*degreeMass S z 4))^2) :
    Valid (mass S z N) (second S z N) (cubic S z N) := by
  let d := 255/10000*degreeMass S z 2+579/10000*degreeMass S z 4
  let r := remainder (mass S z N) (second S z N)
  have hx := degreeMass_nonneg S z 2
  have hy := degreeMass_nonneg S z 4
  have he := even_sum S z N hn
  have hd : 0 ≤ d := by unfold d; positivity
  have hm : 0 ≤ mass S z N := (add_nonneg hx hy).trans he
  have hd' : d ≤ r := by
    unfold d r
    linarith only [even_reserve S z N hn hr hi hc,hx,hy]
  have h₁ : |172/1000*cubic S z 4| ≤ √(mass S z N)*d := by
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs,mul_pow (√_),Real.sq_sqrt hm]
    exact (fourth_cost hx hy hb).trans (mul_le_mul_of_nonneg_right he (sq_nonneg _))
  have h₂ : |172/1000*(cubic S z N-cubic S z 4)| ≤ √(mass S z N)*(r-d) := by
    apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (sqrt_nonneg _) (sub_nonneg.mpr hd'))).mp
    rw [sq_abs,mul_pow (√_),Real.sq_sqrt hm]
    exact ht
  have h₃ : |172/1000*cubic S z N| ≤ √(mass S z N)*r := by
    rw [show 172/1000*cubic S z N = 172/1000*(cubic S z N-cubic S z 4)+
      172/1000*cubic S z 4 by ring]
    apply (abs_add_le _ _).trans
    linarith only [h₁,h₂]
  have h₄ := pow_le_pow_left₀ (abs_nonneg _) h₃ 2
  rw [sq_abs,mul_pow (√_),Real.sq_sqrt hm] at h₄
  exact ⟨hd.trans hd',h₄⟩

end Strichartz.Free.Gauss.PolynomialTest

namespace Strichartz.Free.Gauss.PolynomialTest
open Tensor

variable (S : Finset R3)

/-- The next output row has a strictly smaller quadratic coefficient than
the generic bound for degrees at least six. -/
theorem refined_five (a : R3 → ℝ) :
    total S a 5 ≤ 38688/100000 * G S a 5 := by
  have ht := Tensor.compare S a Tensor.third 1
  norm_num [total,W,G,w,g,sum_range_succ,Nat.factorial] at ht ⊢
  linarith only [gain_five S a,ht]

theorem exact_three (a : R3 → ℝ) :
    total S a 3 = 216/1000 * G S a 3 + 24/100 * (M S a 1 1/80) := by
  norm_num [total,W,G,w,g,sum_range_succ,Nat.factorial]
  ring

theorem trace_three (a : R3 → ℝ) : M S a 1 1/80 ≤ G S a 3 := by
  have h := Tensor.compare S a Tensor.third 0
  norm_num [G,g,Nat.factorial] at h ⊢
  linarith only [h]

variable (z : R3 → ℂ)

def thirdTrace := (M S (fun x => (z x).re) 1 1 + M S (fun x => (z x).im) 1 1)/80
def fourthTrace := (M S (fun x => (z x).re) 0 2 + M S (fun x => (z x).im) 0 2)/960

theorem trace_column : column S z = thirdTrace S z + fourthTrace S z := by
  rw [column_eq,thirdTrace,fourthTrace]
  ring

theorem trace_deficit : 0 ≤ degreeMass S z 3 - thirdTrace S z := by
  rw [degreeMass,thirdTrace,add_div]
  exact sub_nonneg.mpr (add_le_add (trace_three S _) (trace_three S _))

private theorem initial_five (a : R3 → ℝ) (h : Cancel S a) :
    9/8 * (∑ n ∈ range (5+1), total S a n) +
    2308/1000000 * (∑ n ∈ range (5+1), G S a n) +
    38592/1000000 * G S a 2 + 16592/1000000 * G S a 3 +
    70992/1000000 * G S a 4 + 8352/1000000 * G S a 5 +
    184/1000 * (G S a 3 - M S a 1 1/80) + 104/10000 * (M S a 0 2/960) ≤
    4459/10000 * (∑ n ∈ range (5+1), G S a n) +
    86/1000 * (M S a 1 1/80 + M S a 0 2/960) := by
  have h₀ := gain_degree S a h 0
  have h₁ := gain_degree S a h 1
  norm_num [sum_range_succ] at h₀ h₁ ⊢
  linarith only [h₀,h₁,exact_two S a h,exact_three S a,refined_four S a,refined_five S a]

/-- After charging the fourth cubic row, the remaining quadratic
budget keeps every low-degree mass and the trace deficit in degree three. -/
theorem tail_reserve (N : ℕ) (hn : 5 ≤ N)
    (hr : Cancel S (fun x => (z x).re)) (hi : Cancel S (fun x => (z x).im))
    (hc : column S z ≤ 3/5) :
    2308/1000000 * mass S z N + 13092/1000000 * (degreeMass S z 2 + degreeMass S z 4) +
    16592/1000000 * degreeMass S z 3 + 8352/1000000 * degreeMass S z 5 +
    184/1000 * (degreeMass S z 3 - thirdTrace S z) + 104/10000 * fourthTrace S z ≤
    remainder (mass S z N) (second S z N) -
      (255/10000*degreeMass S z 2+579/10000*degreeMass S z 4) := by
  induction N, hn using Nat.le_induction with
  | base =>
    rw [column_eq] at hc
    unfold remainder mass second degreeMass thirdTrace fourthTrace
    simp only [sum_add_distrib]
    linarith only [initial_five S _ hr,initial_five S _ hi,hc]
  | succ n hn ih =>
    have h₁ := gain_higher S (fun x => (z x).re) (n+1) (by omega)
    have h₂ := gain_higher S (fun x => (z x).im) (n+1) (by omega)
    unfold remainder mass second at ih ⊢
    rw [sum_range_succ _ (n+1),sum_range_succ _ (n+1)]
    linarith only [ih,h₁,h₂]

end Strichartz.Free.Gauss.PolynomialTest
