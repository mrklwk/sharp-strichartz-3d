module

public import Strichartz.StabilityBlocks
import all Strichartz.StabilityBlocks

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The eleven intervals for the planar two-copy test. A datum for the last
interval is used both at its interior points and above m = 67/100. -/
noncomputable section
namespace Strichartz.Free.Stability
open Gauss

def point : ℕ → ℝ
  | 0 => 1956/10000
  | 1 => 2035/10000
  | 2 => 225/1000
  | 3 => 27/100
  | 4 => 32/100
  | 5 => 40/100
  | 6 => 50/100
  | 7 => 56/100
  | 8 => 61/100
  | 9 => 64/100
  | 10 => 66/100
  | _ => 67/100

def multiplier (j : ℕ) : ℝ := if j = 0 then 11/5 else if j < 5 then 2 else 0
def odds (x : ℝ) := x/(1-x)

private theorem odds_mono {x y : ℝ} (h : x ≤ y) (hy : y < 1) : odds x ≤ odds y := by
  rw [odds,odds,div_le_div_iff₀ (sub_pos.mpr (h.trans_lt hy)) (sub_pos.mpr hy)]
  linarith

theorem cover {m : ℝ} (h₁ : 489/2500 ≤ m) (h₂ : m ≤ 67/100) :
    ∃ j : ℕ, j < 11 ∧ point j ≤ m ∧ m ≤ point (j+1) ∧
      (2/5 ≤ m → multiplier j = 0) := by
  by_cases h0 : m < point 1
  · refine ⟨0,by decide,?_,h0.le,?_⟩ <;> norm_num [point,multiplier] at h₁ h0 ⊢ <;> linarith
  by_cases h1 : m < point 2
  · refine ⟨1,by decide,?_,h1.le,?_⟩ <;> norm_num [point,multiplier] at h0 h1 ⊢ <;> linarith
  by_cases h2 : m < point 3
  · refine ⟨2,by decide,?_,h2.le,?_⟩ <;> norm_num [point,multiplier] at h1 h2 ⊢ <;> linarith
  by_cases h3 : m < point 4
  · refine ⟨3,by decide,?_,h3.le,?_⟩ <;> norm_num [point,multiplier] at h2 h3 ⊢ <;> linarith
  by_cases h4 : m < point 5
  · refine ⟨4,by decide,?_,h4.le,?_⟩ <;> norm_num [point,multiplier] at h3 h4 ⊢ <;> linarith
  by_cases h5 : m < point 6
  · refine ⟨5,by decide,?_,h5.le,?_⟩ <;> norm_num [point,multiplier] at h4 h5 ⊢
    linarith
  by_cases h6 : m < point 7
  · refine ⟨6,by decide,?_,h6.le,?_⟩ <;> norm_num [point,multiplier] at h5 h6 ⊢
    linarith
  by_cases h7 : m < point 8
  · refine ⟨7,by decide,?_,h7.le,?_⟩ <;> norm_num [point,multiplier] at h6 h7 ⊢
    linarith
  by_cases h8 : m < point 9
  · refine ⟨8,by decide,?_,h8.le,?_⟩ <;> norm_num [point,multiplier] at h7 h8 ⊢
    linarith
  by_cases h9 : m < point 10
  · refine ⟨9,by decide,?_,h9.le,?_⟩ <;> norm_num [point,multiplier] at h8 h9 ⊢
    linarith
  exact ⟨10,by decide,le_of_not_gt h9,h₂,fun _ => by norm_num [multiplier]⟩

/-- The eleven instances of the Hermite decomposition and matrix estimate.
The parameter in the table is the squared overlap, while the rank-two tests
use its odds ratio. -/
def Table := ∀ (g G : PlaneH) (a : ℂ), ‖g‖ = 1 → Width a G →
  below g (overlap g G) → 489/2500 ≤ overlap g G →
  ∀ j : ℕ, j < 11 → ∃ h : BlockData g G (multiplier j)
    (odds (point j)) (odds (point (j+1))), j = 10 → ∀ i, 11/50 ≤ h.x i

theorem Table.two (ht : Table) : TwoCopy := by
  intro g G a hg hG hb hm
  constructor
  · intro hm'
    obtain ⟨j,hj,h₁,h₂,hz⟩ := cover hm hm'
    obtain ⟨h,_⟩ := ht g G a hg hG hb hm j hj
    have hp : 0 ≤ multiplier j := by unfold multiplier; split_ifs <;> norm_num
    have hu : multiplier j ≤ 11/5 := by unfold multiplier; split_ifs <;> norm_num
    have hc : point (j+1) < 1 := by interval_cases j <;> norm_num [point]
    exact ⟨multiplier j,h.W,hp,hu,hz,h.inequality hp
      (odds_mono h₁ (h₂.trans_lt hc)) (odds_mono h₂ hc)⟩
  · intro _
    obtain ⟨h,hx⟩ := ht g G a hg hG hb hm 10 (by decide)
    refine ⟨h.W,hasSum_le (fun i => mul_le_mul_of_nonneg_right (hx rfl i) (h.pos i))
      (h.mass.mul_left (11/50)) h.weighted,?_⟩
    have hl : 0 ≤ multiplier 10 := by norm_num [multiplier]
    have hi := h.inequality (r := 67/33) hl (by norm_num [odds,point]) (by norm_num [odds,point])
    norm_num [multiplier,intercept] at hi
    linarith only [hi]

theorem stable_from_table (hd : Data) (ht : Table) {g : PlaneH} (hg : ‖g‖ = 1)
    (h : D g < 29/200) :
    ∃ (a : ℂ) (G : PlaneH), Width a G ∧ 67/100 < overlap g G ∧
      29/66*(1-overlap g G) ≤ D g :=
  stable attained hd.six ht.two hg h

theorem head_from_table (hd : Data) (ht : Table) {F : H} {ι : Type}
    (d : Decomposition F ι) (h : 1-d.headPlane < 29/200) : d.StablePlane :=
  from_data hd ht.two d h

end Strichartz.Free.Stability
