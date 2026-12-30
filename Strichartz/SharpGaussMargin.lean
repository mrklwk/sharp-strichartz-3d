module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import all Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
import all Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
import all Mathlib.Tactic.Positivity

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Quantitative margins for the closest Gaussian test

Cubing preserves order on the entire real line. On each interval the
cubed difference is a polynomial of degree five, bounded below by a
linear combination of powers, products of the two distances to the
endpoints and a square. No subdivision is required.
-/
noncomputable section
namespace Strichartz.Free.Gauss

def eta (s : ℝ) : ℝ := if s ≤ 3/5 then 9/1000 else 703/100000

def upper (s : ℝ) : ℝ :=
  if s ≤ 3/5 then 991/1000+s*(9/8*(4656/10000)+9/100*(775/1000))
  else 26/25+5403/5000/(9/8)*(4459/10000*s+86/1000*(3/5))

def lower (s : ℝ) : ℝ := (1+s)^(2/3:ℝ)*(1-eta s*(1+s))

theorem eta_nonneg (s : ℝ) : 0 ≤ eta s := by
  unfold eta
  split <;> norm_num

theorem upper_floor {s : ℝ} (h : 0 ≤ s) : 9/10 ≤ upper s := by
  unfold upper
  split <;> linarith only [h]

theorem upper_nonneg {s : ℝ} (h : 0 ≤ s) : 0 ≤ upper s :=
  (by norm_num : (0:ℝ) ≤ 9/10).trans (upper_floor h)

private theorem cube {s : ℝ} (h : 0 ≤ s) :
    ((1+s)^(2/3:ℝ))^3 = (1+s)^2 := by
  rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ 1+s),
    show (2/3:ℝ)*↑(3:ℕ) = 2 by norm_num,Real.rpow_two]

theorem factor_le {s : ℝ} (h : 0 ≤ s) (hu : s ≤ 809/191) : (1+s)^(2/3:ℝ) ≤ 4 := by
  apply (show Odd 3 from ⟨1,rfl⟩).strictMono_pow.le_iff_le.mp
  rw [cube h]
  nlinarith only [h,hu]

theorem factor_le_small {s : ℝ} (h : 0 ≤ s) (hu : s ≤ 36/1000000) :
    (1+s)^(2/3:ℝ) ≤ 1001/1000 := by
  apply (show Odd 3 from ⟨1,rfl⟩).strictMono_pow.le_iff_le.mp
  rw [cube h]
  nlinarith only [h,hu]

private theorem margin_of_cube {s x : ℝ} (h : 0 ≤ s)
    (hp : (upper s + x)^3 ≤ (1-eta s*(1+s))^3*(1+s)^2) :
    upper s + x ≤ lower s := by
  apply (show Odd 3 from ⟨1,rfl⟩).strictMono_pow.le_iff_le.mp
  rw [lower,mul_pow,cube h,mul_comm ((1+s)^2)]
  exact hp

private theorem step {z a : ℝ} (hz : 0 ≤ z) (ha : z ≤ a) (k : ℕ) :
    0 ≤ z^k*(a-z) := mul_nonneg (pow_nonneg hz k) (sub_nonneg.mpr ha)

private theorem large_poly {z : ℝ} (hz : 0 ≤ z) (hu : z ≤ 3472/955) :
    let s := 3/5+z
    (26/25+5403/5000/(9/8)*(4459/10000*s+86/1000*(3/5))+s/10000)^3 ≤
      (1-703/100000*(1+s))^3*(1+s)^2 := by
  dsimp only
  have p := step hz hu
  linarith only [p 0,p 1,p 2,p 3,p 4,pow_nonneg hz 5,sq_nonneg (z*(3472/955-z))]

theorem margin {s : ℝ} (h : 0 ≤ s) (hu : s ≤ 809/191) :
    upper s + s/10000 ≤ lower s := by
  apply margin_of_cube h
  by_cases hs : s ≤ 3/5
  · rw [upper,eta,if_pos hs,if_pos hs]
    have p := step h hs
    linarith only [h,p 1,p 2,p 3,p 4,pow_nonneg h 4]
  · rw [upper,eta,if_neg hs,if_neg hs]
    have hp := large_poly (z := s-3/5) (by linarith only [hs]) (by linarith only [hu])
    simpa only [add_sub_cancel] using hp

theorem margin_small {s : ℝ} (h : 0 ≤ s) (hu : s ≤ 36/1000000) :
    upper s + 57/1000*s ≤ lower s := by
  apply margin_of_cube h
  have hs : s ≤ 3/5 := by linarith only [hu]
  rw [upper,eta,if_pos hs,if_pos hs]
  have p := step h hu
  linarith only [h,p 1,p 2,p 3,p 4,pow_nonneg h 4]

end Strichartz.Free.Gauss
