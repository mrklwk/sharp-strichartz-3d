module

public import Strichartz.SphFee
import all Strichartz.SphFee
public import Strichartz.SphIntMul
import all Strichartz.SphIntMul

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Soundness of the integer price check
The price of each mode is the absolute value of the corresponding
real rate. Adding these fractions dominates the sum of positive parts. -/
noncomputable section
namespace Strichartz.Free.Gauss.Zonal
open Cost

private def absRate (a b c : Index) := |sphRate sphMul a b c (sphFactor a b c)|

private theorem zero_rep : (⟨0,1⟩ : Fr).rep 0 := by simp [Fr.rep]

private theorem price_rep (a b c : Index) : (price a b c).rep (absRate a b c) := by
  unfold price absRate sphRate sphFactor
  split
  next hc =>
    rw [sphMul_zero _ _ _ hc]
    simpa using zero_rep
  simp only [abs_div,abs_mul,abs_of_pos (beta_pos _ _),abs_pow,sq_abs,
    fastAng_eq]
  split
  next h =>
    simp only [h,Nat.cast_zero,zero_div,mul_zero,zero_mul]
    exact zero_rep
  have hd := fastDen_pos a b c
  have he := fastDiv_pos a.2 b.2 c.2
  constructor
  · simp only [IntMul.fac_eq]
    positivity
  · simp only [sphWt,IntMul.fac_eq,fastRad_sq,IntRad.den_beta,Nat.cast_mul,Nat.cast_pow,
      div_eq_mul_inv,mul_inv,inv_inv,one_mul]
    ring

private theorem budget_rep (A : Band) (f : Index → Fr) (g : Index → ℝ)
    (hg : ∀ i, (f i).rep (g i)) : (budget A f).rep (lsum A g) := by
  induction A with
  | nil => exact zero_rep
  | cons i A ih =>
    rw [lsum_cons]
    exact (hg i).plus ih

private theorem invoice_bound (p : Triple) (c : Index) :
    0 < (invoice p c).b ∧
    totalRate sphMul p c ≤ ((invoice p c).a:ℝ) / (invoice p c).b := by
  have h : (invoice p c).rep (lsum p.1 fun a => lsum p.2.1 fun b => absRate a b c) :=
    budget_rep _ _ _ fun a => budget_rep _ _ _ fun b => price_rep a b c
  refine ⟨h.1,le_trans ?_ h.2.le⟩
  exact lsum_le fun a _ => lsum_le fun b _ => max_le (abs_nonneg _) (le_abs_self _)

theorem checkPrice_sound (t : Bid) (h : checkPrice t = true) (c : Index)
    (hc : c ∈ (orient (job t)).2.2) :
    (mult t:ℝ)^2 * totalRate sphMul (orient (job t)) c ≤ (t.n:ℝ)/t.d := by
  simp only [checkPrice,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  let p := orient (job t)
  have hd : (0:ℝ) < t.d := by exact_mod_cast h.1.1
  have hb : (0:ℝ) < (invoice p c).b := by exact_mod_cast (invoice_bound p c).1
  apply le_trans (mul_le_mul_of_nonneg_left (invoice_bound p c).2 (sq_nonneg (mult t:ℝ)))
  rw [← mul_div_assoc,div_le_div_iff₀ hb hd]
  exact_mod_cast h.2 c hc

end Strichartz.Free.Gauss.Zonal
