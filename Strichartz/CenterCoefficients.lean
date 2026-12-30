module

public import Strichartz.LeaderScalar
import all Strichartz.LeaderScalar

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The centered estimate with variable coefficients. A one-variable
polynomial certificate controls the variance in the line factor. -/
noncomputable section
namespace Strichartz.Free.Center

structure Coefficients where
  c₀ : ℝ
  c₁ : ℝ
  c₂ : ℝ
  c₃ : ℝ
  c₄ : ℝ

namespace Coefficients
variable (c : Coefficients)
def b := c.c₀/c.c₁
def K (u B : ℝ) := 4*c.c₁*(2*u+c.b*B)
def W (u B : ℝ) := 9*(u+c.b*B)^2-c.K u B*(2*c.c₃)*B
def D (u B : ℝ) := c.K u B/4*(u-c.b*B)^2
def R (u B M : ℝ) := 2*c.c₂*u^3+c.c₃*(M-B^3)

structure Valid : Prop where
  c₀_pos : 0 < c.c₀
  c₁_pos : 0 < c.c₁
  c₂_nonneg : 0 ≤ c.c₂
  c₃_pos : 0 < c.c₃
  c₄_nonneg : 0 ≤ c.c₄
  last : c.c₀*c.b^2-c.c₃ ≤ c.c₄
  discriminant : ∀ u B : ℝ, 0 ≤ u → 0 ≤ B →
    c.W u B ≤ 0 ∨ B*(c.W u B)^2 ≤ 8*c.c₃*c.c₂*(c.K u B)^2*u^3

variable {c}
theorem Valid.b_pos (hc : c.Valid) : 0 < c.b := div_pos hc.c₀_pos hc.c₁_pos

theorem Valid.K_pos (hc : c.Valid) {u B : ℝ} (hu : 0 ≤ u) (hB : 0 < B) :
    0 < c.K u B := by
  have := hc.c₁_pos
  have := hc.b_pos
  unfold K
  positivity

set_option maxHeartbeats 800000 in
theorem Valid.control (hc : c.Valid) {u B M s : ℝ}
    (hu : 0 ≤ u) (hB : 0 < B) (hs : 0 ≤ s) (hm : (s+B^2)^2 ≤ B*M) :
    0 ≤ c.D u B ∧ 0 ≤ c.R u B M ∧
      9*(u^2-(c.b*B)^2)^2*s ≤ 4*c.D u B*c.R u B M := by
  have hk := hc.K_pos hu hB
  have h₃ := hc.c₃_pos
  have h₂ := hc.c₂_nonneg
  have hM : B^3 ≤ M := by
    apply le_of_mul_le_mul_left _ hB
    linarith only [hm,sq_nonneg s,mul_nonneg hs (sq_nonneg B)]
  refine ⟨by unfold D; positivity,by unfold R; have := sub_nonneg.mpr hM; positivity,?_⟩
  have hq : c.W u B*s*B ≤ c.K u B*(2*c.c₂*u^3*B+c.c₃*s^2) := by
    rcases hc.discriminant u B hu hB.le with hw|hd
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg hw hs) hB.le) (by positivity)
    · apply le_of_mul_le_mul_left _ (show 0 < 4*c.c₃*c.K u B by positivity)
      nlinarith only [mul_le_mul_of_nonneg_left hd hB.le,
        sq_nonneg (2*c.c₃*c.K u B*s-c.W u B*B)]
  have hr : 9*(u+c.b*B)^2*s ≤ c.K u B*c.R u B M := by
    apply le_of_mul_le_mul_left _ hB
    unfold W at hq
    unfold R
    nlinarith only [hq,mul_le_mul_of_nonneg_left hm (mul_nonneg hk.le h₃.le)]
  unfold D
  nlinarith only [mul_le_mul_of_nonneg_left hr (sq_nonneg (u-c.b*B))]

set_option maxHeartbeats 800000 in
theorem Valid.centered (hc : c.Valid) {u B M s l g r : ℝ}
    (hu : 0 ≤ u) (hB : 0 < B) (hs : 0 ≤ s) (hm : (s+B^2)^2 ≤ B*M)
    (hg : 0 ≤ g) (hr : 0 ≤ r) (hl : l^2 ≤ s*g*r) :
    3*(c.c₀*u^2*B*g+u^2*l) ≤
      2*c.c₁*u^3*g+2*c.c₂*u^3*r+c.c₃*M*r+
      (c.c₀*c.b^2*B^3*g-c.c₃*B^3*r)+3*(c.b*B)^2*l := by
  obtain ⟨hd,hR,hp⟩ := hc.control hu hB hs hm
  have hh : 3*(u^2-(c.b*B)^2)*l ≤ c.D u B*g+c.R u B M*r := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith only [mul_le_mul_of_nonneg_left hl (show 0 ≤ 9*(u^2-(c.b*B)^2)^2 by positivity),
      mul_le_mul_of_nonneg_right hp (mul_nonneg hg hr),sq_nonneg (c.D u B*g-c.R u B M*r)]
  have hb : c.c₁*c.b = c.c₀ := mul_div_cancel₀ _ hc.c₁_pos.ne'
  have he : c.D u B = 2*c.c₁*u^3-3*c.c₀*u^2*B+c.c₀*c.b^2*B^3 := by
    unfold D K
    rw [← hb]
    ring
  rw [he] at hh
  unfold R at hh
  linarith only [hh]

end Coefficients
end Strichartz.Free.Center
