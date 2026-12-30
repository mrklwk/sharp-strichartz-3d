module

public import Strichartz.OuterExactProof
import all Strichartz.OuterExactProof

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Uniform bounds outside the central strips. -/
noncomputable section
namespace Strichartz.Free.Stability.Hermite.Outer
open Finset

def pricesOK (u : Plan) (w : Band) := u.price 0=0 ∧ u.price 1=0 ∧
    u.price 2 ≤ w.M ∧ u.price 3 ≤ w.P ∧ w.M ≤ w.P ∧
    8*w.P ≤ 13*w.M + 5*w.R ∧ u.base ≤ w.M ∧
    (u.prices.drop 4).all (fun i => decide (i ≤ w.M)) = true

def safe (w : Band) (M : ℕ) (c : ℚ) :=
  (w.E+w.F:ℚ)*(1000+M*c) ≤ 1000*w.G ∧
  (w.E+w.F*(1-c):ℚ)*(1000+M*c) ≤ 1000*w.G*(1-c)

def model (w : Band) (r : Row) : Prop :=
  48 ≤ r.cutoff ∧ 0 < w.G ∧
    (w.E:ℚ)*(1+r.l/2)^2 = w.G*(r.c/10^6:ℚ) ∧
    (w.F:ℚ)*(1+r.l/2)^2 = w.G*(r.l/2)^2

def fits (w : Band) (r : Row) :=
  0 < w.peak ∧ w.peak ≤ 168/1000 ∧ 0 < w.cap ∧
    405/100 ≤ w.peak^2*(3*r.cutoff+1) ∧
    405/100 ≤ w.cap^2*(3*(w.N/2:ℕ)+1) ∧
    21*w.peak ≤ 40*w.cap ∧
    (w.peak-w.cap)*84*w.N ≤ (40*w.cap-21*w.peak)*441 ∧
    4*w.R*w.cap ≤ w.M*(1-w.cap)

def Valid (r : Row) (u : Plan) (w : Band) :=
  pricesOK u w ∧ safe w w.P (47/1000) ∧ safe w w.M w.cap ∧ model w r ∧ fits w r

instance (u : Plan) (w : Band) (r : Row) : Decidable (Valid r u w) := by
  unfold Valid pricesOK safe model fits
  infer_instance

variable {u : Plan} {w : Band} {r : Row} {n b : ℕ}

theorem safe_goal {M : ℕ} {c : ℚ} (hs : safe w M c)
    (hg : 0 < w.G) (hc : 0 < c) (hn : 3 ≤ n)
    (hp : p n b ≤ c) (he : energy u n b ≤ M*(c:ℝ)*(1-p n b)) : Goal u w n b := by
  have hh : 0 < (c:ℝ) := by exact_mod_cast hc
  have hx := p_nn n b
  have hy := sub_nonneg.mpr (p_lt hn b).le
  have h₁ := (Rat.cast_le (K:=ℝ)).mpr hs.1
  have h₂ := (Rat.cast_le (K:=ℝ)).mpr hs.2
  push_cast at h₁ h₂
  have hz : 0 ≤ w.Z (p n b) := by unfold Band.Z; positivity
  have hz' : w.Z (p n b)*(1000+M*(c:ℝ)) ≤ 1000*(1-p n b) := by
    rw [Band.Z,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    apply le_of_mul_le_mul_left _ hh
    linarith only [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hp),
      mul_le_mul_of_nonneg_left h₂ hx]
  unfold Goal
  linarith only [mul_le_mul_of_nonneg_right hz' hy,mul_le_mul_of_nonneg_left he hz]

theorem price_hi (hu : pricesOK u w) (k : ℕ) (hk : 4 ≤ k) : u.price k ≤ w.M := by
  obtain ⟨_,_,_,_,_,_,hb,hh⟩ := hu
  rw [List.all_eq_true] at hh
  rw [Plan.price]
  cases he : u.prices[k]? with
  | none => exact hb
  | some a =>
    have hi : (u.prices.drop 4)[k-4]? = some a := by
      rw [List.getElem?_drop,Nat.add_sub_of_le hk,he]
    exact of_decide_eq_true (hh a (List.mem_of_getElem? hi))

theorem worst (hu : pricesOK u w) (n b : ℕ) (hn : 96 ≤ n) :
    energy u n b ≤ w.P*p n b*(1-p n b) := by
  have h := cut_bound u n b 1 w.P (by omega) (fun k hk => by
    have ⟨h₀,h₁,h₂,h₃,hm,_⟩ := hu
    rcases lt_or_ge k 4 with h|h
    · interval_cases k
      · simp [h₁]
      · exact_mod_cast h₂.trans hm
      · exact_mod_cast h₃
    exact_mod_cast (price_hi hu k h).trans hm)
  rw [Finset.sum_range_one,q_zero,hu.1] at h
  push_cast at h
  linarith only [h]

theorem good (hu : pricesOK u w) (hn : 96 ≤ n) (hd : D n b ≤ 5.9*n) :
    energy u n b ≤ w.M*p n b*(1-p n b) + w.R*q n b 1 := by
  have h := cut_bound u n b 4 w.M (by omega) (fun k hk => by exact_mod_cast price_hi hu k hk)
  obtain ⟨h₀,h₁,h₂,h₃,hm,hr,_⟩ := hu
  simp only [sum_range_succ,sum_range_zero,zero_add,q_zero,h₀,h₁,Nat.cast_zero] at h
  have hi : (8:ℝ)*w.P ≤ 13*w.M + 5*w.R := by exact_mod_cast hr
  have hm' : (w.M:ℝ) ≤ w.P := by exact_mod_cast hm
  linarith only [h,
    mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr h₂) (q_nn n b 2),
    mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr h₃) (q_nn n b 3),
    mul_le_mul_of_nonneg_left (q_three b hn hd) (sub_nonneg.mpr hm'),
    mul_le_mul_of_nonneg_right hi (q_nn n b 1)]

end Strichartz.Free.Stability.Hermite.Outer
