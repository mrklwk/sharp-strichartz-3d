module

public import Strichartz.ArcJointSigns
import all Strichartz.ArcJointSigns

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Polynomial certificates for the signed comparison on intervals in t. -/
noncomputable section
namespace Strichartz.Schmidt.Joint
set_option maxHeartbeats 8000000
set_option maxRecDepth 5000

theorem near0 {t : ℝ} (hl : 59/200 ≤ t) (hu : t ≤ 72249/200000) :
    Cert (11/100) (2107/100000) (81317/100000) t (t) (123/125) (13/125) (0) (29/66*(1-639/1000*(1+t^2))) := by
  have h (i j : ℕ) := mul_nonneg (pow_nonneg (sub_nonneg.mpr hl) i)
    (pow_nonneg (sub_nonneg.mpr hu) j)
  have ht : 0 < t := by linarith only [hl]
  have ha : 0 ≤ A (11/100) t (t) := by
    simp only [A,w]
    linarith only [h 0 3,h 1 2,h 2 1,h 3 0]
  have hb : 0 ≤ Q (11/100) (2107/100000) t (t) := by
    simp only [Q,A,w]
    linarith only [h 0 4,h 1 3,h 2 2,h 3 1,h 4 0]
  refine ⟨ha,hb,?_⟩
  apply half
  · unfold B; positivity
  · unfold X; positivity
  · simp only [base,loss,X,B,Q,A,w]
    rw [show Free.Center.lineRate (123/125) = 15625/15129 by norm_num [Free.Center.lineRate]]
    linarith only [h 0 6,h 1 5,h 2 4,h 3 3,h 4 2,h 5 1,h 6 0]

theorem near1 {t : ℝ} (hl : 72249/200000 ≤ t) (hu : t ≤ 19/50) :
    Cert (11/100) (2107/100000) (81317/100000) t (t) (123/125) (13/125) (0) (29/66*(1-639/1000*(1+t^2))) := by
  have h (i j : ℕ) := mul_nonneg (pow_nonneg (sub_nonneg.mpr hl) i)
    (pow_nonneg (sub_nonneg.mpr hu) j)
  have ht : 0 < t := by linarith only [hl]
  have ha : 0 ≤ A (11/100) t (t) := by
    simp only [A,w]
    linarith only [h 0 3,h 1 2,h 2 1,h 3 0]
  have hb : 0 ≤ Q (11/100) (2107/100000) t (t) := by
    simp only [Q,A,w]
    linarith only [h 0 4,h 1 3,h 2 2,h 3 1,h 4 0]
  refine ⟨ha,hb,?_⟩
  apply planar ht
  · unfold X; positivity
  · simp only [X,B,Q,A,w]
    linarith only [h 0 8,h 1 7,h 2 6,h 3 5,h 4 4,h 5 3,h 6 2,h 7 1,h 8 0]
  · simp only [base,loss,X,B,Q,A,w]
    rw [show Free.Center.lineRate (123/125) = 15625/15129 by norm_num [Free.Center.lineRate]]
    linarith only [h 0 10,h 1 9,h 2 8,h 3 7,h 4 6,h 5 5,h 6 4,h 7 3,h 8 2,h 9 1,h 10 0]

theorem near2 {t : ℝ} (hl : 19/50 ≤ t) (hu : t ≤ 417/1000) :
    Cert (11/100) (2107/100000) (81317/100000) t (3*t-772/1000) (123/125) (13/125) (0) (29/66*(1-639/1000*(1+t^2))) := by
  have h (i j : ℕ) := mul_nonneg (pow_nonneg (sub_nonneg.mpr hl) i)
    (pow_nonneg (sub_nonneg.mpr hu) j)
  have ht : 0 < t := by linarith only [hl]
  have ha : 0 ≤ A (11/100) t (3*t-772/1000) := by
    simp only [A,w]
    linarith only [h 0 3,h 1 2,h 2 1,h 3 0]
  have hb : 0 ≤ Q (11/100) (2107/100000) t (3*t-772/1000) := by
    simp only [Q,A,w]
    linarith only [h 0 4,h 1 3,h 2 2,h 3 1,h 4 0]
  refine ⟨ha,hb,?_⟩
  apply planar ht
  · unfold X; positivity
  · simp only [X,B,Q,A,w]
    linarith only [h 0 8,h 1 7,h 2 6,h 3 5,h 4 4,h 5 3,h 6 2,h 7 1,h 8 0]
  · simp only [base,loss,X,B,Q,A,w]
    rw [show Free.Center.lineRate (123/125) = 15625/15129 by norm_num [Free.Center.lineRate]]
    linarith only [h 0 10,h 1 9,h 2 8,h 3 7,h 4 6,h 5 5,h 6 4,h 7 3,h 8 2,h 9 1,h 10 0]

theorem near3 {t : ℝ} (hl : 417/1000 ≤ t) (hu : t ≤ 49/100) :
    Cert (3/20) (81/2000) (763/1000) t (235/100*t-52/100) (247/250) (13/125) (0) (29/66*(1-639/1000*(1+t^2))) := by
  have h (i j : ℕ) := mul_nonneg (pow_nonneg (sub_nonneg.mpr hl) i)
    (pow_nonneg (sub_nonneg.mpr hu) j)
  have ht : 0 < t := by linarith only [hl]
  have ha : 0 ≤ A (3/20) t (235/100*t-52/100) := by
    simp only [A,w]
    linarith only [h 0 3,h 1 2,h 2 1,h 3 0]
  have hb : 0 ≤ Q (3/20) (81/2000) t (235/100*t-52/100) := by
    simp only [Q,A,w]
    linarith only [h 0 4,h 1 3,h 2 2,h 3 1,h 4 0]
  refine ⟨ha,hb,?_⟩
  apply planar ht
  · unfold X; positivity
  · simp only [X,B,Q,A,w]
    linarith only [h 0 8,h 1 7,h 2 6,h 3 5,h 4 4,h 5 3,h 6 2,h 7 1,h 8 0]
  · simp only [base,loss,X,B,Q,A,w]
    rw [show Free.Center.lineRate (247/250) = 62500/61009 by norm_num [Free.Center.lineRate]]
    linarith only [h 0 10,h 1 9,h 2 8,h 3 7,h 4 6,h 5 5,h 6 4,h 7 3,h 8 2,h 9 1,h 10 0]

theorem near4 {t : ℝ} (hl : 49/100 ≤ t) (hu : t ≤ 281/500) :
    Cert (3/20) (81/2000) (763/1000) t (3/2*t-8/100) (247/250) (13/125) (0) (29/66*(1-639/1000*(1+t^2))) := by
  have h (i j : ℕ) := mul_nonneg (pow_nonneg (sub_nonneg.mpr hl) i)
    (pow_nonneg (sub_nonneg.mpr hu) j)
  have ht : 0 < t := by linarith only [hl]
  have ha : 0 ≤ A (3/20) t (3/2*t-8/100) := by
    simp only [A,w]
    linarith only [h 0 3,h 1 2,h 2 1,h 3 0]
  have hb : 0 ≤ Q (3/20) (81/2000) t (3/2*t-8/100) := by
    simp only [Q,A,w]
    linarith only [h 0 4,h 1 3,h 2 2,h 3 1,h 4 0]
  refine ⟨ha,hb,?_⟩
  apply meet ht
  · simp only [X,B,Q,A,w]
    linarith only [h 0 8,h 1 7,h 2 6,h 3 5,h 4 4,h 5 3,h 6 2,h 7 1,h 8 0]
  · simp only [X,B,Q,A,w]
    linarith only [h 0 6,h 1 5,h 2 4,h 3 3,h 4 2,h 5 1,h 6 0]
  · simp only [base,loss,X,B,Q,A,w]
    rw [show Free.Center.lineRate (247/250) = 62500/61009 by norm_num [Free.Center.lineRate]]
    linarith only [h 0 8,h 1 7,h 2 6,h 3 5,h 4 4,h 5 3,h 6 2,h 7 1,h 8 0]

end Strichartz.Schmidt.Joint
