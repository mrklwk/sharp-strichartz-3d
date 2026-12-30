module

public import Strichartz.SeedRate
import all Strichartz.SeedRate

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Polynomial certificates for the signed comparison on intervals in t. -/
noncomputable section
namespace Strichartz.Schmidt.Joint
set_option maxHeartbeats 8000000
set_option maxRecDepth 5000

theorem seed2 {t : ℝ} (hl : 420/1000 ≤ t) (hu : t ≤ 489/1000) :
    Cert (1/5) (678/10000) (7078/10000) t (t+3/250) (19/20) 0 (2228/10000)
        (29/66*(1-639/1000*(1+t^2))) ∧
      Rate (1/5) (678/10000) t (t+3/250) (19/20) := by
  have h (i j : ℕ) := mul_nonneg (pow_nonneg (sub_nonneg.mpr hl) i)
    (pow_nonneg (sub_nonneg.mpr hu) j)
  have ht : 0 < t := by linarith only [hl]
  have ha : 0 ≤ A (1/5) t (t+3/250) := by
    simp only [A,w]
    linarith only [h 0 3,h 1 2,h 2 1,h 3 0]
  have hb : 0 ≤ Q (1/5) (678/10000) t (t+3/250) := by
    simp only [Q,A,w]
    linarith only [h 0 4,h 1 3,h 2 2,h 3 1,h 4 0]
  refine ⟨⟨ha,hb,?_⟩,?_⟩
  · apply planar ht
    · unfold X; positivity
    · simp only [X,B,Q,A,w]
      linarith only [h 0 8,h 1 7,h 2 6,h 3 5,h 4 4,h 5 3,h 6 2,h 7 1,h 8 0]
    · simp only [base,loss,X,B,Q,A,w]
      rw [show Free.Center.lineRate (19/20) = 400/361 by norm_num [Free.Center.lineRate]]
      linarith only [h 0 10,h 1 9,h 2 8,h 3 7,h 4 6,h 5 5,h 6 4,h 7 3,h 8 2,h 9 1,h 10 0]
  · simp only [Rate,Q,A,w]
    rw [show Free.Center.lineRate (19/20) = 400/361 by norm_num [Free.Center.lineRate]]
    linarith only [h 0 4,h 1 3,h 2 2,h 3 1,h 4 0]

theorem seed3 {t : ℝ} (hl : 489/1000 ≤ t) (hu : t ≤ 562/1000) :
    Cert (1/5) (678/10000) (7078/10000) t (t+3/250) (19/20) 0 (2228/10000)
        (29/66*(1-639/1000*(1+t^2))) ∧
      Rate (1/5) (678/10000) t (t+3/250) (19/20) := by
  have h (i j : ℕ) := mul_nonneg (pow_nonneg (sub_nonneg.mpr hl) i)
    (pow_nonneg (sub_nonneg.mpr hu) j)
  have ht : 0 < t := by linarith only [hl]
  have ha : 0 ≤ A (1/5) t (t+3/250) := by
    simp only [A,w]
    linarith only [h 0 3,h 1 2,h 2 1,h 3 0]
  have hb : 0 ≤ Q (1/5) (678/10000) t (t+3/250) := by
    simp only [Q,A,w]
    linarith only [h 0 4,h 1 3,h 2 2,h 3 1,h 4 0]
  refine ⟨⟨ha,hb,?_⟩,?_⟩
  · apply meet ht
    · simp only [X,B,Q,A,w]
      linarith only [h 0 8,h 1 7,h 2 6,h 3 5,h 4 4,h 5 3,h 6 2,h 7 1,h 8 0]
    · simp only [X,B,Q,A,w]
      linarith only [h 0 6,h 1 5,h 2 4,h 3 3,h 4 2,h 5 1,h 6 0]
    · simp only [base,loss,X,B,Q,A,w]
      rw [show Free.Center.lineRate (19/20) = 400/361 by norm_num [Free.Center.lineRate]]
      linarith only [h 0 8,h 1 7,h 2 6,h 3 5,h 4 4,h 5 3,h 6 2,h 7 1,h 8 0]
  · simp only [Rate,Q,A,w]
    rw [show Free.Center.lineRate (19/20) = 400/361 by norm_num [Free.Center.lineRate]]
    linarith only [h 0 4,h 1 3,h 2 2,h 3 1,h 4 0]

end Strichartz.Schmidt.Joint
