module

public import Strichartz.Signed
import all Strichartz.Signed

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-!
# Supporting lines at all the final table parameters

Dividing the polynomial by (x-1)² leaves a polynomial H of degree eight.
A second division by (x-r)² leaves a linear remainder. Both the quotient
and remainder are certified coefficient by coefficient over the rationals.
-/
noncomputable section
namespace Strichartz.Tables

structure Tangent where
  u : ℕ
  v : ℕ
  pivot : ℕ

def scale : ℕ := 1000000

def check {α : Type} [Field α] [LinearOrder α] (a d r : α) : Prop :=
  let c := 1-8*a+7*d
  let q₆ := 3*d
  let q₅ := 6*d + 2*r*q₆
  let q₄ := 9*d + 2*r*q₅ - r^2*q₆
  let q₃ := -6*a + 12*d + 2*r*q₄ - r^2*q₅
  let q₂ := -12*a + 15*d + 2*r*q₃ - r^2*q₄
  let q₁ := -18*a + 18*d + 2*r*q₂ - r^2*q₃
  let q₀ := 3*c + 2*r*q₁ - r^2*q₂
  0 < 4-14*a+10*d ∧ 0 ≤ q₆ ∧ 0 ≤ q₅ ∧ 0 ≤ q₄ ∧ 0 ≤ q₃ ∧ 0 ≤ q₂ ∧
  0 ≤ q₁ ∧ 0 ≤ q₀ ∧ 0 ≤ 2*c+2*r*q₀-r^2*q₁ ∧ 0 ≤ c-r^2*q₀

def Tangent.good (w : Tangent) : Prop :=
  let a := (w.u : ℚ) / scale
  check a (a^2 + (w.v : ℚ) / scale) ((w.pivot : ℚ) / 100000)

instance (w : Tangent) : Decidable w.good := by
  unfold Tangent.good check
  dsimp only
  infer_instance

def Tangent.a (w : Tangent) : ℝ := w.u / (scale : ℝ)
def Tangent.β (w : Tangent) : ℝ := w.v / (scale : ℝ)
def Tangent.r (w : Tangent) : ℝ := w.pivot / (100000 : ℝ)

set_option maxHeartbeats 2800000

theorem Tangent.lift (w : Tangent) (h : w.good) : check w.a (w.a^2+w.β) w.r := by
  unfold Tangent.good check at h
  unfold Tangent.a Tangent.β Tangent.r check
  dsimp only at h ⊢
  simp only [← Rat.cast_le (K := ℝ), ← Rat.cast_lt (K := ℝ)] at h
  push_cast at h
  exact h

theorem support {a β r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ β)
    (h : check a (a^2+β) r) :
    SupportingLine a β ((1-a)^2+β) ((4-14*a+10*(a^2+β))/3) := by
  generalize he : a^2+β = d at h ⊢
  unfold check at h
  dsimp only at h
  obtain ⟨hs,h₆,h₅,h₄,h₃,h₂,h₁,h₀,hv,hu⟩ := h
  refine ⟨ha,hb,by linarith only [hs],?_⟩
  intro x hx
  rw [he, show (1-a)^2+β=1-2*a+d by linarith only [he]]
  have hmul : ∀ (c : ℝ), 0 ≤ c → ∀ i : ℕ, 0 ≤ (x-1)^2*(x-r)^2*x^i*c :=
    fun c hc i => by positivity
  linarith only [hmul _ h₀ 0, hmul _ h₁ 1, hmul _ h₂ 2, hmul _ h₃ 3,
    hmul _ h₄ 4, hmul _ h₅ 5, hmul _ h₆ 6,
    mul_nonneg (sq_nonneg (x-1)) hu, mul_nonneg (mul_nonneg (sq_nonneg (x-1)) hx) hv]

theorem Tangent.valid (w : Tangent) (h : w.good) :
    SupportingLine w.a w.β ((1-w.a)^2+w.β) ((4-14*w.a+10*(w.a^2+w.β))/3) :=
  support (by unfold Tangent.a scale; positivity)
    (by unfold Tangent.β scale; positivity) (w.lift h)

end Strichartz.Tables
