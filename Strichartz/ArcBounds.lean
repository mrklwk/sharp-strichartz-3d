module

public import Strichartz.Affine
import all Strichartz.Affine

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-!
# From arc estimates to the endpoint tests of Section 7

The square roots are bounded by a chord and a tangent on each of two
intervals. This leaves two trials in the line factor. In the planar
factor the tests are the four alternatives of maxcheck, written after
multiplication by their positive denominators.
-/

noncomputable section
namespace Strichartz.ArcBounds
open Affine

/-- A lower chord for √(1−y). This also applies to a one-point interval. -/
theorem chord {y l h : ℝ} (h₀ : l ≤ y) (h₁ : y ≤ h) (hh : h < 1) :
    Real.sqrt (1-l) - (y-l)/(Real.sqrt (1-l)+Real.sqrt (1-h)) ≤ Real.sqrt (1-y) := by
  have hl : 0 < 1-l := by linarith
  have hy : 0 < 1-y := by linarith
  have ht := Real.sqrt_le_sqrt (show 1-h ≤ 1-y by linarith)
  have hs := Real.sqrt_le_sqrt (show 1-y ≤ 1-l by linarith)
  apply sub_le_comm.mp
  apply (le_div_iff₀ (by positivity : 0 < Real.sqrt (1-l)+Real.sqrt (1-h))).mpr
  linarith only [Real.sq_sqrt hl.le,Real.sq_sqrt hy.le,
    mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr ht)]

theorem tangent {y b : ℝ} (hy : 0 ≤ y) (hb : 0 < b) :
    Real.sqrt y ≤ b/2 + y/(2*b) := by
  rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity : 0 < 2*b)]
  linarith only [sq_nonneg (Real.sqrt y-b),Real.sq_sqrt hy]

/-- C is a lower bound for B and N an upper bound for the error norm.
The positive parameter b fixes the tangent for the second square root. -/
structure Profile where
  C : ℝ
  N : ℝ
  b : ℝ
  C_nonneg : 0 ≤ C
  N_nonneg : 0 ≤ N
  b_pos : 0 < b

def Profile.slope (a : Profile) (l h : ℝ) :=
  a.C / (Real.sqrt (1-l)+Real.sqrt (1-h))

def Profile.I (a : Profile) (l h : ℝ) :=
  a.C*Real.sqrt (1-l) + a.slope l h*l - a.N*a.b/2

def Profile.J (a : Profile) (l h : ℝ) := a.slope l h + a.N/(2*a.b)

def Profile.value (a : Profile) (y : ℝ) :=
  a.C*Real.sqrt (1-y) - a.N*Real.sqrt y

theorem Profile.J_nonneg (a : Profile) (l h : ℝ) : 0 ≤ a.J l h := by
  have hc := a.C_nonneg
  have hn := a.N_nonneg
  have hb := a.b_pos
  unfold J slope
  positivity

theorem Profile.lower (a : Profile) {l h y Y : ℝ}
    (hy : 0 ≤ y) (h₀ : l ≤ y) (h₁ : y ≤ h) (hh : h < 1) (hu : y ≤ Y) :
    a.I l h - a.J l h * Y ≤ a.value y := by
  have h₁' := mul_le_mul_of_nonneg_left (chord h₀ h₁ hh) a.C_nonneg
  have h₂' := mul_le_mul_of_nonneg_left (tangent hy a.b_pos) a.N_nonneg
  have h₃' := mul_le_mul_of_nonneg_left hu (a.J_nonneg l h)
  unfold I J slope value
  unfold J slope at h₃'
  simp only [div_eq_mul_inv] at h₁' h₂' h₃' ⊢
  linarith only [h₁',h₂',h₃']

theorem Profile.enclose (a : Profile) (y : ℝ) {B N : ℝ}
    (hB : a.C ≤ B) (hN : N ≤ a.N) :
    a.value y ≤ B*Real.sqrt (1-y) - N*Real.sqrt y :=
  sub_le_sub (mul_le_mul_of_nonneg_right hB (Real.sqrt_nonneg _))
    (mul_le_mul_of_nonneg_right hN (Real.sqrt_nonneg _))

def lo (t : ℝ) := 439/1000*(1-639/1000*(1+t^2))
def hi : ℝ := 29/200

def halfSign (J B X D : ℝ) := 0 < -J+B*D-X*(1/2)
def planarSign (t J B X D : ℝ) :=
  0 < (-J+B*D)*(2*t^2*(1+t^2)) - X*(D+3/2*t^4)
def pairSign (t J B X D : ℝ) :=
  0 < (-J+B*D)*(9*t^2) - X*(7*D)
def crossSign (t J B X : ℝ) :=
  0 < -J*(10+28*t^2) + 27*B*t^4 - 21*X*t^2

/-- One can apply any one bound for x throughout the interval, or check
the two nonconstant bounds at the appropriate endpoints and their crossing. -/
def Checks (t J B X : ℝ) : Prop :=
  (halfSign J B X (lo t) ∧ halfSign J B X hi) ∨
  (planarSign t J B X (lo t) ∧ planarSign t J B X hi) ∨
  (pairSign t J B X (lo t) ∧ pairSign t J B X hi) ∨
  (pairSign t J B X (lo t) ∧ planarSign t J B X hi ∧ crossSign t J B X)

variable {t D x J B X m : ℝ}

private theorem fraction {a b : ℝ} (hb : 0 < b)
    (h : 0 < (-J+B*D)*b-X*a) : obj J B X D (a/b) < 0 := by
  unfold obj
  rw [← mul_div_assoc]
  have ht : X*a/b < -J+B*D := (div_lt_iff₀ hb).mpr (sub_pos.mp h)
  linarith only [ht]

theorem Checks.negative (h : Checks t J B X)
    (ht : 0 ≤ t) (hm : m ≤ 1) (hp : m < 639/1000*(1+t^2))
    (hs : 29/66*(1-m) ≤ D) (hD : D < 29/200) (hX : 0 ≤ X)
    (hx : x ≤ min (1/2) (min (planar t D) (pair t D))) :
    obj J B X D x < 0 := by
  obtain ⟨hL,ht'⟩ := small_range ht hm hp hs hD
  have ht₀ : 0 < t := by linarith only [ht']
  have hp₁ (u : ℝ) (h : planarSign t J B X u) : obj J B X u (planar t u) < 0 :=
    fraction (by positivity) h
  have hp₂ (u : ℝ) (h : pairSign t J B X u) : obj J B X u (pair t u) < 0 :=
    fraction (by positivity) h
  obtain ⟨hc,hb⟩ := le_min_iff.mp hx
  rcases h with h | h | h | h
  · have hh (u : ℝ) (g : halfSign J B X u) : obj J B X u (cut (1/2) 0 u) < 0 := by
      unfold halfSign at g
      unfold obj cut
      linarith only [g]
    exact one_cut hX hL.le hD.le (by simpa [cut] using hc) (hh _ h.1) (hh _ h.2)
  · have eq (u : ℝ) : planar t u = cut ((3/2*t^4)/(2*t^2*(1+t^2))) (1/(2*t^2*(1+t^2))) u :=
      by unfold planar cut; ring
    have h₁ := hp₁ _ h.1
    have h₂ := hp₁ _ h.2
    have hu := (le_min_iff.mp hb).1
    rw [eq] at hu h₁ h₂
    exact one_cut hX hL.le hD.le hu h₁ h₂
  · have eq (u : ℝ) : pair t u = cut 0 (7/(9*t^2)) u := by unfold pair cut; ring
    have h₁ := hp₂ _ h.1
    have h₂ := hp₂ _ h.2
    have hu := (le_min_iff.mp hb).2
    rw [eq] at hu h₁ h₂
    exact one_cut hX hL.le hD.le hu h₁ h₂
  · have mono (u : ℝ) {y z : ℝ} (hy : y ≤ z) (hz : obj J B X u z < 0) :
        obj J B X u y < 0 := by
      unfold obj at *
      linarith only [hz,mul_le_mul_of_nonneg_left hy hX]
    have he : obj J B X (crossSmall t) (crossValue t) < 0 := by
      unfold obj crossSmall crossValue
      apply lt_of_mul_lt_mul_right _ (show 0 ≤ 10+28*t^2 by positivity)
      have hp' : 0 < 10+28*t^2 := by positivity
      rw [zero_mul,add_mul,sub_mul,mul_assoc B,mul_assoc X,div_mul_cancel₀ _ hp'.ne',
        div_mul_cancel₀ _ hp'.ne']
      have h' := h.2.2
      unfold crossSign at h'
      linarith only [h']
    exact (small_case ht hm hp hs hD hX hx
      (mono _ (min_le_right _ _) (hp₂ _ h.1))
      (mono _ (min_le_left _ _) (hp₁ _ h.2.1)) (fun _ _ => he)).2

def lineMax : ℝ := 156/1000
def planeMin (t₁ : ℝ) := 1-639/1000*(1+t₁^2)
def planeMax : ℝ := (29/200)/(439/1000)

/-- The terms independent of y₁ and y₂ in the lower bound for the
arc saving have sum −S, where S = λ S(t₁) − E₁ − E₂. -/
def intercept (p q : Profile) (t₁ J A S : ℝ) :=
  J + A*(S - p.I 0 lineMax - q.I (planeMin t₁) planeMax)

def planarCoeff (q : Profile) (t₁ B A : ℝ) :=
  B - A*(q.J (planeMin t₁) planeMax / (439/1000))

/-- R is the magnitude of the coefficient of δ before the arc terms
are inserted. The new line variable is 2u/3. -/
def lineCoeff (p : Profile) (L R A : ℝ) :=
  L + 3/2*(R*(46/100)-A*p.J 0 lineMax)

variable {t₁ A L R u V δ S G : ℝ} {p q : Profile}

/-- Bound both root terms, use the worst possible planar deficit for
the Gaussian distance, and substitute the linear line estimates. -/
theorem majorize
    (ht : 0 ≤ t) (ht₁ : t ≤ t₁)
    (hm : m ≤ 1) (hp : m < 639/1000*(1+t^2))
    (hs : 29/66*(1-m) ≤ D) (hD : D < 29/200)
    (hu : 0 ≤ u) (hu' : u ≤ lineMax) (hV : 2*u/3 ≤ V) (hδ : 46/100*u ≤ δ)
    (hA : 0 ≤ A) (hL : 0 ≤ L) (hR : 0 ≤ R)
    (hg : p.value u + q.value (1-m) - S ≤ G) :
    obj J B X D x - L*V - R*δ - A*G ≤
      obj (intercept p q t₁ J A S - lineCoeff p L R A * (2*u/3))
          (planarCoeff q t₁ B A) X D x := by
  have h₀ : planeMin t₁ ≤ 1-m := by
    unfold planeMin
    linarith only [hp,pow_le_pow_left₀ ht ht₁ 2]
  have h₁ : 1-m ≤ D/(439/1000) := by
    apply (le_div_iff₀ (by norm_num : (0:ℝ) < 439/1000)).mpr
    linarith only [hm,hs]
  have h₂ : D/(439/1000) ≤ planeMax := by unfold planeMax; linarith only [hD]
  have h₃ := p.lower hu hu hu' (by norm_num [lineMax]) le_rfl
  have h₄ := q.lower (sub_nonneg.mpr hm) h₀ (h₁.trans h₂) (by norm_num [planeMax]) h₁
  have h₅ := mul_le_mul_of_nonneg_left (sub_le_sub (add_le_add h₃ h₄) le_rfl |>.trans hg) hA
  unfold obj intercept lineCoeff planarCoeff
  linarith only [h₅,mul_le_mul_of_nonneg_left hV hL,mul_le_mul_of_nonneg_left hδ hR]

/-- For fixed D and x the interval for 2u/3 has endpoints 0 and .104.
The sign of the new line coefficient may be arbitrary. -/
theorem line_endpoints (hu : 0 ≤ u) (hu' : u ≤ lineMax)
    (hz : obj J B X D x < 0) (he : obj (J-L*(104/1000)) B X D x < 0) :
    obj (J-L*(2*u/3)) B X D x < 0 := by
  unfold obj at *
  unfold lineMax at hu'
  rcases le_total 0 L with h | h
  · linarith only [hz,mul_nonneg h hu]
  · linarith only [he,mul_nonpos_of_nonpos_of_nonneg h (sub_nonneg.mpr hu')]

theorem final_case
    (ht : 0 ≤ t) (ht₁ : t ≤ t₁)
    (hm : m ≤ 1) (hp : m < 639/1000*(1+t^2))
    (hs : 29/66*(1-m) ≤ D) (hD : D < 29/200)
    (hu : 0 ≤ u) (hu' : u ≤ lineMax) (hV : 2*u/3 ≤ V) (hδ : 46/100*u ≤ δ)
    (hA : 0 ≤ A) (hL : 0 ≤ L) (hR : 0 ≤ R) (hX : 0 ≤ X)
    (hx : x ≤ min (1/2) (min (planar t D) (pair t D)))
    (hg : p.value u + q.value (1-m) - S ≤ G)
    (h₀ : Checks t (intercept p q t₁ J A S) (planarCoeff q t₁ B A) X)
    (h₁ : Checks t (intercept p q t₁ J A S - lineCoeff p L R A*(104/1000))
      (planarCoeff q t₁ B A) X) :
    obj J B X D x - L*V - R*δ - A*G < 0 :=
  (majorize ht ht₁ hm hp hs hD hu hu' hV hδ hA hL hR hg).trans_lt
    (line_endpoints hu hu' (h₀.negative ht hm hp hs hD hX hx)
      (h₁.negative ht hm hp hs hD hX hx))

/-! ## The sum of overlaps in the two common test widths -/

def radius (t : ℝ) := Real.sqrt (191/1000*(1+t^2))

def sumLimit (t : ℝ) :=
  if 1+radius t ≤ 2*(1-t) then (1+radius t)/Real.sqrt (1-t^2)
  else 2*Real.sqrt ((radius t+t)/(1+t))

private theorem small_width {a b U W : ℝ} (ht : 0 ≤ t) (ht' : t < 1)
    (hu : 0 ≤ U) (hw : 0 ≤ W) (he : U*W=(a+b)^2)
    (hm : (1+t)*U+(1-t)*W ≤ 2*(1+radius t)) :
    a+b ≤ (1+radius t)/Real.sqrt (1-t^2) := by
  have hp : 0 < 1-t^2 := by
    have := pow_lt_pow_left₀ ht' ht (by decide : 2 ≠ 0)
    linarith
  apply (le_div_iff₀ (Real.sqrt_pos.2 hp)).mpr
  have hr : 0 ≤ 1 + radius t := by unfold radius; positivity
  apply le_of_sq_le_sq _ hr
  rw [mul_pow, Real.sq_sqrt hp.le, ← he]
  have h₀ : 0 ≤ (1+t)*U+(1-t)*W :=
    add_nonneg (by positivity) (mul_nonneg (sub_nonneg.mpr ht'.le) hw)
  have hsq := pow_le_pow_left₀ h₀ hm 2
  linarith only [hsq,sq_nonneg ((1+t)*U-(1-t)*W)]

private theorem large_width {a b U W : ℝ} (ht : 0 ≤ t) (ht' : t < 1)
    (hs : 2*(1-t) ≤ 1+radius t) (hw : 0 ≤ W) (hw' : W ≤ 2)
    (he : U*W=(a+b)^2) (hm : (1+t)*U+(1-t)*W ≤ 2*(1+radius t)) :
    a+b ≤ 2*Real.sqrt ((radius t+t)/(1+t)) := by
  have hr : 0 ≤ radius t := Real.sqrt_nonneg _
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity : 0 ≤ (radius t+t)/(1+t)),← he,
    ← mul_div_assoc,le_div_iff₀ (by positivity : 0 < 1+t)]
  have hd : 0 ≤ 2*(1+radius t) - (1-t)*(W+2) := by
    linarith only [hs,mul_nonneg (sub_nonneg.mpr ht'.le) (sub_nonneg.mpr hw')]
  linarith only [mul_le_mul_of_nonneg_right hm hw,mul_nonneg (sub_nonneg.mpr hw') hd]

/-- No trigonometric parametrization is needed. The product of
1+ab−q and 1+ab+q equals the square of the sum of overlaps. -/
theorem overlap_sum {a b : ℝ}
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (ht : 0 ≤ t) (ht₁ : t ≤ t₁) (ht₁' : t₁ < 1)
    (h : a*b-t*Real.sqrt ((1-a^2)*(1-b^2)) ≤ radius t) :
    a+b ≤ sumLimit t₁ := by
  let q := Real.sqrt ((1-a^2)*(1-b^2))
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  have h₀ : 0 ≤ t₁ := ht.trans ht₁
  have hx : 0 ≤ 1-a^2 := by linarith only [pow_le_pow_left₀ ha ha' 2]
  have hy : 0 ≤ 1-b^2 := by linarith only [pow_le_pow_left₀ hb hb' 2]
  have hq₂ : q^2 = (1-a^2)*(1-b^2) := Real.sq_sqrt (mul_nonneg hx hy)
  have hq' : q ≤ 1-a*b := by
    apply le_of_sq_le_sq
    · linarith only [hq₂,sq_nonneg (a-b)]
    · linarith only [mul_le_mul ha' hb' hb zero_le_one]
  have hq₀ : a*b-t*q ≤ radius t := h
  have hrad : radius t ≤ radius t₁ :=
    Real.sqrt_le_sqrt (by linarith only [pow_le_pow_left₀ ht ht₁ 2])
  have hm : (1+t₁)*(1+a*b-q)+(1-t₁)*(1+a*b+q) ≤ 2*(1+radius t₁) := by
    linarith only [hrad,hq₀,mul_le_mul_of_nonneg_right ht₁ hq]
  have he : (1+a*b-q)*(1+a*b+q)=(a+b)^2 := by linarith only [hq₂]
  have hw : 0 ≤ 1+a*b+q := by positivity
  unfold sumLimit
  split
  · exact small_width h₀ ht₁' (by linarith only [hq',mul_nonneg ha hb]) hw he hm
  · rename_i hn
    exact large_width h₀ ht₁' (not_le.mp hn).le hw (by linarith only [hq']) he hm

/-! ## Combining the two radial coefficient estimates -/

/-- The radial coefficients can run over the entire tail. The estimate
uses their real parts, which suffice for the common choice of phase. -/
theorem tail_bound {f g : ℕ → ℝ} {y N U W Z : ℝ} (hN : 0 ≤ N)
    (hf : HasSum (fun i => f i ^ 2) U) (hg : HasSum (fun i => g i ^ 2) W)
    (hz : HasSum (fun i => f i * g i) Z) (hu : U ≤ N^2) (hw : W ≤ y) :
    -(N*Real.sqrt y) ≤ Z := by
  have hn := hz.neg
  unfold HasSum at hn hf hg
  have hc := le_of_tendsto_of_tendsto' hn (hf.sqrt.mul hg.sqrt) (fun s => by
    simpa only [neg_mul, neg_sq] using
      Real.sum_mul_le_sqrt_mul_sqrt s (fun i => -f i) g)
  have he := Real.sqrt_le_sqrt hu
  rw [Real.sqrt_sq hN] at he
  exact neg_le.mp (hc.trans (mul_le_mul he (Real.sqrt_le_sqrt hw)
    (Real.sqrt_nonneg _) hN))

/-- The bound before Cauchy–Schwarz. Here G is the weighted contribution
of one arc and Y is the overlap in that factor. The functions f and g
index the combined test coefficients and real radial coefficients from
degree two onwards. The bound on their mixed sum uses the two tangent
tests, one for the arc and one for the common Gaussian. -/
def Radial (a : Profile) (y E G Y k : ℝ) : Prop :=
  ∃ (f g : ℕ → ℝ) (U W Z B : ℝ),
    HasSum (fun i => f i ^ 2) U ∧ HasSum (fun i => g i ^ 2) W ∧
    HasSum (fun i => f i*g i) Z ∧ U ≤ a.N^2 ∧ W ≤ y ∧ a.C ≤ B ∧
    E + B*Real.sqrt (1-y) + Z ≤ G + k*Y

theorem Radial.bound {a : Profile} {y E G Y k : ℝ}
    (h : Radial a y E G Y k) : E + a.value y ≤ G + k*Y := by
  obtain ⟨f,g,U,W,Z,B,hf,hg,hz,hu,hw,hb,he⟩ := h
  have hl := tail_bound a.N_nonneg hf hg hz hu hw
  unfold Profile.value
  linarith only [he, hl, mul_le_mul_of_nonneg_right hb (Real.sqrt_nonneg (1-y))]

variable {a b k E₁ E₂ G₁ G₂ : ℝ}

/-- The single upper bound on Y₁ + Y₂ controls both terms with the
common multiplier k. The result supplies the arc hypothesis of final_case. -/
theorem arc_saving
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (ht : 0 ≤ t) (ht₁ : t ≤ t₁) (ht₁' : t₁ < 1)
    (h : a*b-t*Real.sqrt ((1-a^2)*(1-b^2)) ≤ radius t)
    (hk : 0 ≤ k) (h₁ : Radial p u E₁ G₁ a k) (h₂ : Radial q (1-m) E₂ G₂ b k) :
    p.value u + q.value (1-m) - (k*sumLimit t₁-E₁-E₂) ≤ G₁+G₂ := by
  have he := overlap_sum ha ha' hb hb' ht ht₁ ht₁' h
  linarith only [h₁.bound,h₂.bound,mul_le_mul_of_nonneg_left he hk]

/-- The two radial estimates and the endpoint comparisons exclude a
nonnegative value of the signed upper estimate on a given rectangle. -/
theorem from_radial
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (ht : 0 ≤ t) (ht₁ : t ≤ t₁) (ht₁' : t₁ < 1)
    (h : a*b-t*Real.sqrt ((1-a^2)*(1-b^2)) ≤ radius t)
    (hk : 0 ≤ k) (h₁ : Radial p u E₁ G₁ a k) (h₂ : Radial q (1-m) E₂ G₂ b k)
    (hm : m ≤ 1) (hp : m < 639/1000*(1+t^2))
    (hs : 29/66*(1-m) ≤ D) (hD : D < 29/200)
    (hu : 0 ≤ u) (hu' : u ≤ lineMax) (hV : 2*u/3 ≤ V) (hδ : 46/100*u ≤ δ)
    (hA : 0 ≤ A) (hL : 0 ≤ L) (hR : 0 ≤ R) (hX : 0 ≤ X)
    (hx : x ≤ min (1/2) (min (planar t D) (pair t D)))
    (hz : Checks t (intercept p q t₁ J A (k*sumLimit t₁-E₁-E₂)) (planarCoeff q t₁ B A) X)
    (he : Checks t (intercept p q t₁ J A (k*sumLimit t₁-E₁-E₂) - lineCoeff p L R A*(104/1000))
      (planarCoeff q t₁ B A) X) :
    obj J B X D x - L*V - R*δ - A*(G₁+G₂) < 0 :=
  final_case ht ht₁ hm hp hs hD hu hu' hV hδ hA hL hR hX hx
    (arc_saving ha ha' hb hb' ht ht₁ ht₁' h hk h₁ h₂) hz he

/-- Error estimate for the terms of order ≥ 19 after the pure square of
the common test has been summed exactly. The index n denotes order n+19.
The two input bounds absorb the sine factor, |Z| ≤ 1 and the pointwise
bounds on the radius parameters. -/
theorem high_orders {f g c : ℕ → ℝ} {r z k U F : ℝ}
    (hr : 0 ≤ r) (hr' : r < 1) (hz : 0 ≤ z) (hz' : z ≤ 1)
    (hk : 0 ≤ k) (hU : 0 ≤ U)
    (hf : ∀ n, |f n| ≤ U/(19*Real.pi)*r^(n+19))
    (hg : ∀ n, |g n| ≤ k*z^(n+19))
    (hc : ∀ n, 0 ≤ c n ∧ c n ≤ 1)
    (hs : HasSum (fun n => c n*(f n^2 + 2*f n*g n)) F) :
    F ≤ U^2*r^38/(19^2*Real.pi^2*(1-r^2)) + 2*k*U*(r*z)^19/(19*Real.pi*(1-r*z)) := by
  have hr₂ : r^2 < 1 := by linarith only [pow_lt_pow_left₀ hr' hr (by decide : 2 ≠ 0)]
  have hrz : r*z < 1 := by linarith only [hr',mul_le_mul_of_nonneg_left hz' hr]
  have hf₀ := (hasSum_geometric_of_lt_one (sq_nonneg r) hr₂).mul_left
    ((U/(19*Real.pi))^2*r^38)
  have hg₀ := (hasSum_geometric_of_lt_one (mul_nonneg hr hz) hrz).mul_left
    (2*k*(U/(19*Real.pi))*(r*z)^19)
  apply le_trans (hasSum_le _ hs (hf₀.add hg₀))
  · apply le_of_eq
    simp only [div_eq_mul_inv,mul_inv]
    ring
  · intro n
    have h₁ := hf n
    have h₂ := hg n
    have h₃ := mul_le_mul h₁ h₂ (abs_nonneg _) (by positivity)
    have h₄ := pow_le_pow_left₀ (abs_nonneg _) h₁ 2
    rw [sq_abs,mul_pow,pow_add,mul_pow,← pow_mul,← pow_mul,show 19*2=38 by decide,
      mul_comm n 2,pow_mul] at h₄
    have h₅ : f n*g n ≤ U/(19*Real.pi)*k*((r*z)^n*(r*z)^19) := by
      have hm := (abs_le.mp (by rw [abs_mul]; exact h₃ : |f n*g n| ≤
        U/(19*Real.pi)*r^(n+19)*(k*z^(n+19)))).2
      rw [← pow_add,mul_pow]
      linarith only [hm]
    rcases le_total (f n^2 + 2*f n*g n) 0 with hn|hn
    · exact (mul_nonpos_of_nonneg_of_nonpos (hc n).1 hn).trans (by positivity)
    · have hm := mul_le_mul_of_nonneg_right (hc n).2 hn
      linarith only [hm,h₄,h₅]

end Strichartz.ArcBounds
