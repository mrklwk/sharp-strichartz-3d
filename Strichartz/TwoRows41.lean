module

public import Mathlib.Analysis.Real.Sqrt
import all Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
import all Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
import all Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
import all Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
import all Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
import all Mathlib.Tactic.Positivity

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! A two-endpoint test for the planar Strichartz deficit. -/
noncomputable section
namespace Strichartz.Free.Stability.TwoRows

-- If a quartic is evaluated at 1-h and 1+k, the first test also uses its
-- derivative at 1-h with multiplier e. The following eliminates C, the
-- entire quadratic coefficient at 1.
theorem eliminate {h k e C s gap : ℝ}
    (hh : 0 ≤ h) (hk : 0 < k) (he : h+k ≤ 2*e)
    (hu : e ≤ 2) (hv : k ≤ 2) (hg : 0 < gap)
    (left : gap ≤ (e-h)*s - h*(2*e-h)*C)
    (right : gap ≤ k*s + k^2*C) : gap ≤ 2*s := by
  have he' : 0 < e := by linarith
  have hp : 0 ≤ h*(2*e-h) := mul_nonneg hh (by linarith)
  let W := k^2 + h*(2*e-h)
  let V := k^2*(e-h) + h*(2*e-h)*k
  have hW : 0 < W := add_pos_of_pos_of_nonneg (pow_pos hk 2) hp
  have hV : 0 < V := by
    have ident : V = k*(e*k + h*(2*e-h-k)) := by unfold V; ring
    rw [ident]
    exact mul_pos hk (add_pos_of_pos_of_nonneg (mul_pos he' hk)
      (mul_nonneg hh (by linarith)))
  have hVW : V ≤ 2*W := by
    unfold V W
    linarith only [mul_le_mul_of_nonneg_left (show e-h ≤ 2 by linarith) (sq_nonneg k),
      mul_le_mul_of_nonneg_left hv hp]
  have hb : W*gap ≤ V*s := by
    unfold V W
    linarith only [mul_le_mul_of_nonneg_left left (sq_nonneg k),
      mul_le_mul_of_nonneg_left right hp]
  have hs : 0 < s := pos_of_mul_pos_right ((mul_pos hW hg).trans_le hb) hV.le
  apply le_of_mul_le_mul_left _ hW
  linarith only [hb,mul_le_mul_of_nonneg_right hVW hs.le]

def P (D B E m t : ℝ) :=
  D + 2*(t-1)*B + (t-1)^2*E - 29/200*(1-m+m*t^2)^2

def P' (B E m t : ℝ) :=
  2*B + 2*(t-1)*E - 4*(29/200)*m*t*(1-m+m*t^2)

theorem slope_bound {D B E m a b : ℝ}
    (hm : 0 ≤ m) (ha' : a ≤ 1) (hb : 1 < b) (hb' : b ≤ 3)
    (hab : b ≤ 16/5*a) (hd : D < 29/200)
    (left : 0 ≤ P D B E m a + 11/10*a*P' B E m a)
    (right : 0 ≤ P D B E m b) :
    (29/200-D)/4 ≤ B-2*m*D := by
  let h := 1-a
  let k := b-1
  let e := 11/10*a
  let s := 2*(B-2*m*(29/200))
  let C := E - 29/200*(2*m+4*m^2)
  have hh : 0 ≤ h := by unfold h; linarith
  have hk : 0 < k := by unfold k; linarith
  have he : h+k ≤ 2*e := by unfold h k e; linarith
  have hh' : h ≤ 1 := by unfold h; linarith
  have ht : 0 ≤ 4*e*(3-h)-h*(4-h) := by
    linarith only [mul_nonneg (show 0 ≤ 2*e-h by linarith) (show 0 ≤ 3-h by linarith),
      mul_nonneg hh (show 0 ≤ 2-h by linarith)]
  have l : 29/200-D ≤ (e-h)*s - h*(2*e-h)*C := by
    have h0 := mul_nonneg (mul_nonneg (sq_nonneg m) (sq_nonneg h)) ht
    unfold P P' at left
    unfold e h at h0
    unfold e h s C
    linarith only [left,h0]
  have r : 29/200-D ≤ k*s + k^2*C := by
    have h0 := mul_nonneg (sq_nonneg m) (mul_nonneg (pow_nonneg hk.le 3)
      (show 0 ≤ 4+k by linarith))
    unfold P at right
    unfold k at h0
    unfold k s C
    linarith only [right,h0]
  have h0 := eliminate hh hk he (by unfold e; linarith) (by unfold k; linarith)
    (sub_pos.mpr hd) l r
  unfold s at h0
  linarith only [h0,mul_nonneg hm (sub_pos.mpr hd).le]


-- W, Z and V are the three sums of the original row.  The coefficient
-- of the ground mode is now multiplied by t*(1+l/2).
def Test (D B E m l r : ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → ∃ W Z V : ℝ,
    2*m*(1+l/2)^2*Z = 2*m*W + (l/2)^2*E ∧
    V ≤ 2*r*W*(1-m) - 29/200*(1+r)*(1+r+2*l*r)*(1-m)^2 ∧
    2*m*(t*(1+l/2))^2*Z - V ≤
      D + 2*(t*(1+l/2)-1)*B + (t*(1+l/2)-1)^2*E

theorem endpoint {D B E m l r t : ℝ} (row : Test D B E m l r)
    (ht : 0 ≤ t) (he : m*t^2 = r*(1-m)) :
    0 ≤ P D B E m t + l/2*t*P' B E m t := by
  obtain ⟨W,Z,V,hz,hv,hq⟩ := row t ht
  have h1 : (1-m+m*t^2)^2 = (1+r)^2*(1-m)^2 := by rw [he]; ring
  have h2 : m*t^2*(1-m+m*t^2) = r*(1+r)*(1-m)^2 := by rw [he]; ring
  unfold P P'
  rw [h1]
  linarith only [hq,hv,congrArg (fun x : ℝ => t^2*x) hz,
    congrArg (fun x : ℝ => W*x) he, congrArg (fun x : ℝ => l*x) h2]

theorem two_rows {D B E m : ℝ} (low : Test D B E m (11/5) (489/2011))
    (high : Test D B E m 0 (67/33))
    (hm : 489/2500 ≤ m) (hm' : m < 67/100) (hd : D < 29/200) :
    (29/200-D)/4 ≤ B-2*m*D := by
  have hp : 0 < m := by linarith
  have hn : 0 < 1-m := by linarith
  let a := Real.sqrt (489/2011*(1-m)/m)
  let b := Real.sqrt (67/33*(1-m)/m)
  have h0 : 0 ≤ a := Real.sqrt_nonneg _
  have h1 : 0 ≤ b := Real.sqrt_nonneg _
  have ha : m*a^2 = 489/2011*(1-m) := by
    unfold a
    rw [Real.sq_sqrt (by positivity),mul_div_cancel₀ _ hp.ne']
  have hb : m*b^2 = 67/33*(1-m) := by
    unfold b
    rw [Real.sq_sqrt (by positivity),mul_div_cancel₀ _ hp.ne']
  have ha' : a ≤ 1 := by
    have h : a^2 ≤ 1 := le_of_mul_le_mul_left (by linarith only [ha,hm]) hp
    nlinarith only [h]
  have hb' : 1 < b := by
    have h : 1 < b^2 := lt_of_mul_lt_mul_left (by linarith only [hb,hm']) hp.le
    nlinarith only [h,h1]
  have hb'' : b ≤ 3 := by
    have h : b^2 ≤ 9 := le_of_mul_le_mul_left (by linarith only [hb,hm]) hp
    nlinarith only [h]
  have hab : b ≤ 16/5*a := by
    have h : b^2 ≤ (16/5*a)^2 :=
      le_of_mul_le_mul_left (by linarith only [ha,hb,hn]) hp
    nlinarith only [h,h0,h1,mul_nonneg h0 h1]
  apply slope_bound (E := E) hp.le ha' hb' hb'' hab hd
  · linarith only [endpoint low h0 ha]
  · linarith only [endpoint high h1 hb]


-- The last original row evaluated on the unchanged vector.
def Last (D m : ℝ) : Prop :=
  ∃ W : ℝ, 11/50*(1-m) ≤ W ∧
  ∀ r : ℝ, 33/17 ≤ r → r ≤ 67/33 →
    2*(m-r*(1-m))*W + 29/200*(1+r)^2*(1-m)^2 ≤ D

theorem last_row {D m : ℝ} (high : Last D m) (hm : m ≤ 1)
    (hd : D < 29/200) (hn : 33/50 ≤ m) :
    67/100 < m ∧ 29/66*(1-m) ≤ D := by
  obtain ⟨W,hw,h⟩ := high
  have hm' : 67/100 < m := by
    by_contra! hh
    have hp : 0 < 1-m := by linarith
    have he := h (m/(1-m))
      ((le_div_iff₀ hp).mpr (by linarith)) ((div_le_iff₀ hp).mpr (by linarith))
    have hid : 2*(m-m/(1-m)*(1-m))*W + 29/200*(1+m/(1-m))^2*(1-m)^2 = 29/200 := by
      field_simp
      ring
    exact hd.not_ge (hid ▸ he)
  refine ⟨hm',?_⟩
  have hr := h (67/33) (by norm_num) le_rfl
  have h0 : 0 ≤ 2*(m-67/33*(1-m)) := by linarith
  linarith only [hr, mul_le_mul_of_nonneg_left hw h0,
    mul_nonneg (sub_nonneg.mpr hm'.le) (sub_nonneg.mpr hm)]

-- S D m means the pair (deficit, squared maximal overlap) occurs.
-- The trial input is normalized after subtracting t times its best
-- Gaussian projection. The last inequality uses sqrt(.66) < .813.
def Move (S : ℝ → ℝ → Prop) (D m B E : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → t ≤ 1/500 →
  ∃ D' m' : ℝ, S D' m' ∧
    D'*(1-2*t*m+t^2*m)^2 = D - 2*t*B + t^2*E ∧
    m'*(1-2*t*m+t^2*m) ≤ (813/1000+t)^2

theorem step {S : ℝ → ℝ → Prop} {D B E m t : ℝ} (h : Move S D m B E)
    (hD : 0 ≤ D) (hm : 0 ≤ m) (hm' : m ≤ 33/50) (hE : E ≤ 4)
    (ht : 0 < t) (ht' : t ≤ 1/500) (hs : 3*t ≤ B - 2*m*D) :
    ∃ D' m' : ℝ, S D' m' ∧ m' ≤ 67/100 ∧ D' + t^2 ≤ D := by
  obtain ⟨D',m',hp,he,hb⟩ := h t ht ht'
  let R := 1-2*t*m+t^2*m
  have h0 : 1-2*t ≤ R := by
    unfold R
    linarith only [mul_nonneg (sq_nonneg t) hm,mul_le_mul_of_nonneg_left hm' ht.le,ht]
  have hr : 0 < R := by linarith
  have h1 : R ≤ 1 := by
    unfold R
    linarith only [mul_le_mul_of_nonneg_right
      (show t^2 ≤ 2*t by nlinarith only [ht,ht']) hm]
  refine ⟨D',m',hp,?_,?_⟩
  · apply le_of_mul_le_mul_right _ hr
    change m'*R ≤ _ at hb
    linarith only [hb,h0,ht',mul_le_mul_of_nonneg_left ht' ht.le]
  · apply le_of_mul_le_mul_right _ (sq_pos_of_pos hr)
    have h2 : 1-4*t*m ≤ R^2 := by
      unfold R
      linarith only [sq_nonneg (1-2*t*m+t^2*m-1),mul_nonneg (sq_nonneg t) hm]
    have h3 : R^2 ≤ 1 := pow_le_one₀ hr.le h1
    change D'*R^2 = _ at he
    linarith only [he,mul_le_mul_of_nonneg_left h2 hD,
      mul_le_mul_of_nonneg_left hE (sq_nonneg t),mul_le_mul_of_nonneg_left hs ht.le,
      mul_le_mul_of_nonneg_left h3 (sq_nonneg t),sq_nonneg t]

theorem stability {S : ℝ → ℝ → Prop}
    (nonneg : ∀ D m, S D m → 0 ≤ D)
    (data : ∀ D m, S D m → D < 29/200 →
      489/2500 ≤ m ∧ m ≤ 1 ∧ Last D m ∧
      (m < 33/50 → ∃ B E, E ≤ 4 ∧ Move S D m B E ∧
      Test D B E m (11/5) (489/2011) ∧ Test D B E m 0 (67/33)))
    {D m : ℝ} (hp : S D m) (hd : D < 29/200) :
    67/100 < m ∧ 29/66*(1-m) ≤ D := by
  obtain ⟨_,hm,hl,_⟩ := data _ _ hp hd
  apply last_row hl hm hd
  by_contra! h
  let t := (29/200-D)/100
  have ht : 0 < t := by unfold t; linarith
  have ht' : t ≤ 1/500 := by unfold t; linarith only [nonneg _ _ hp]
  have descend (n : ℕ) : ∃ d u : ℝ, S d u ∧ u ≤ 67/100 ∧ d + n*t^2 ≤ D := by
    induction n with
    | zero => exact ⟨D,m,hp,by linarith,by simp⟩
    | succ n ih =>
      obtain ⟨d,u,hu,hb,hc⟩ := ih
      have he : d ≤ D := le_trans (le_add_of_nonneg_right (by positivity)) hc
      have hx := he.trans_lt hd
      obtain ⟨hmin,hmax,hlast,hi⟩ := data d u hu hx
      have hu' : u < 33/50 := by
        by_contra! hf
        exact hb.not_gt (last_row hlast hmax hx hf).1
      obtain ⟨B,E,hE,move,low,high⟩ := hi hu'
      have hs := two_rows low high hmin (by linarith only [hu']) hx
      obtain ⟨d',u',hu₂,hb₂,hc₂⟩ := step move (nonneg _ _ hu)
        (by linarith only [hmin]) hu'.le hE ht ht'
        (by unfold t; linarith only [hs,he,hd])
      refine ⟨d',u',hu₂,hb₂,?_⟩
      push_cast
      linarith only [hc,hc₂]
  obtain ⟨n,hn⟩ := exists_nat_gt (D/t^2)
  obtain ⟨d,u,hdu,_,hc⟩ := descend n
  linarith only [hc,(div_lt_iff₀ (sq_pos_of_pos ht)).mp hn,nonneg _ _ hdu]

#print axioms two_rows
#print axioms stability
end Strichartz.Free.Stability.TwoRows
