module

public import Strichartz.StabilityVariation
import all Strichartz.StabilityVariation

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! From the two-copy inequalities (29) to the exact planar stability constant.
Instead of passing to the infimum, a finite number of equal descent steps
would give a strictly negative squared norm. -/
noncomputable section
open MeasureTheory
namespace Strichartz.Free.Stability
open Gauss

/-- For each unit vector a Gaussian realizes the maximum. -/
def Attainment := ∀ g : PlaneH, ‖g‖ = 1 →
  ∃ (a : ℂ) (G : PlaneH), Width a G ∧ below g (overlap g G)

/-- The relative sphere and frame inputs used in the six-copy argument. -/
def SixCopy := ∀ (g : PlaneH) (m : ℝ), ‖g‖ = 1 → D g < 29/200 → below g m →
  ∃ C : ℕ → ℝ, Compression (D g) C ∧
  ∃ (α : Type) (_ : MeasurableSpace α) (ν : Measure α) (U B : α → ℝ), Frame ν U B C m

/-- The needed instances of (29). The real number w represents the weighted
sum of the nonconstant squared coefficients. The second case uses the
last row at its right endpoint, where every weight is at least 11/50. -/
def Row (d b m : ℝ) : Prop :=
  (m ≤ 67/100 → ∃ l w : ℝ, 0 ≤ l ∧ l ≤ 11/5 ∧ (2/5 ≤ m → l = 0) ∧
    let r := m/(1-m)
    2*(m-r*(1-m))*w + 29/200*(1+r)*(1+r+2*l*r)*(1-m)^2 ≤ d + l*b) ∧
  (67/100 < m → ∃ w : ℝ, 11/50*(1-m) ≤ w ∧
    2*(m-67/33*(1-m))*w + 29/200*(1+67/33)^2*(1-m)^2 ≤ d)

def TwoCopy := ∀ (g G : PlaneH) (a : ℂ), ‖g‖ = 1 → Width a G →
  below g (overlap g G) → 489/2500 ≤ overlap g G →
  Row (D g) (moment g G) (overlap g G)

theorem Row.low {d b m : ℝ} (h : Row d b m) (hm : m ≤ 67/100) (hm₀ : 0 ≤ m)
    (hd : d < 29/200) : m < 2/5 ∧ (29/200 - d)/3 ≤ b - 2*m*d := by
  obtain ⟨l,w,hl₀,hl,hlz,he⟩ := h.1 hm
  have hn : 0 < 1-m := by linarith
  have heq : 2*(m-m/(1-m)*(1-m))*w +
      29/200*(1+m/(1-m))*(1+m/(1-m)+2*l*(m/(1-m)))*(1-m)^2 =
      29/200*(1+2*l*m) := by
    field_simp
    ring
  dsimp at he
  rw [heq] at he
  have hlp : 0 < l := by
    apply lt_of_le_of_ne hl₀
    intro h0
    rw [← h0] at he
    linarith
  refine ⟨lt_of_not_ge fun hu => hlp.ne' (hlz hu),?_⟩
  apply le_of_mul_le_mul_left _ hlp
  linarith only [he,mul_le_mul_of_nonneg_right hl (sub_pos.mpr hd).le,
    mul_nonneg (mul_nonneg hl₀ hm₀) (sub_pos.mpr hd).le,hd]

theorem Row.high {d b m : ℝ} (h : Row d b m) (hm : 67/100 < m) (hm₁ : m ≤ 1) :
    29/66*(1-m) ≤ d := by
  obtain ⟨w,hw,he⟩ := h.2 hm
  have h0 : 0 ≤ 2*(m-67/33*(1-m)) := by linarith
  linarith only [he,mul_le_mul_of_nonneg_left hw h0,
    mul_nonneg (sub_nonneg.mpr hm.le) (sub_nonneg.mpr hm₁)]

theorem get_row (h₁ : Attainment) (h₂ : SixCopy) (h₃ : TwoCopy)
    {g : PlaneH} (hg : ‖g‖ = 1) (hd : D g < 29/200) :
    ∃ (a : ℂ) (G : PlaneH), Width a G ∧ below g (overlap g G) ∧
    Row (D g) (moment g G) (overlap g G) := by
  obtain ⟨a,G,hG,hb⟩ := h₁ g hg
  obtain ⟨C,hc,α,hα,ν,U,B,hf⟩ := h₂ g _ hg hd hb
  have hm := overlap_bound hc hd hf.upper
  exact ⟨a,G,hG,hb,h₃ g G a hg hG hb (by linarith only [hm])⟩

theorem no_small (h₁ : Attainment) (h₂ : SixCopy) (h₃ : TwoCopy)
    {g : PlaneH} (hg : ‖g‖ = 1) (hb : below g (67/100)) : 29/200 ≤ D g := by
  by_contra! hd
  let t := (29/200 - D g)/100
  have ht : 0 < t := by unfold t; linarith
  have ht₁ : t ≤ 1/100 := by unfold t; linarith only [D_nonneg g]
  have descend (n : ℕ) : ∃ u : PlaneH, ‖u‖ = 1 ∧ below u (67/100) ∧
      D u + n*t^2 ≤ D g := by
    induction n with
    | zero => exact ⟨g,hg,hb,by simp⟩
    | succ n ih =>
      obtain ⟨u,hu,hb',he⟩ := ih
      have hv : D u ≤ D g := le_trans (le_add_of_nonneg_right (by positivity)) he
      obtain ⟨a,G,hG,hbG,hrow⟩ := get_row h₁ h₂ h₃ hu (hv.trans_lt hd)
      obtain ⟨hl,hs⟩ := hrow.low (hb' hG) (sq_nonneg _) (hv.trans_lt hd)
      have hlow : below u (2/5) := fun hp => (hbG hp).trans hl.le
      have hs' : 3*t ≤ slope u G := by
        unfold t slope
        linarith only [hv,hd,hs]
      obtain ⟨v,hv,hb'',he'⟩ := decrease hu hG hlow ht ht₁ hs'
      refine ⟨v,hv,hb'',?_⟩
      push_cast
      linarith only [he,he']
  obtain ⟨n,hn⟩ := exists_nat_gt (D g/t^2)
  obtain ⟨u,_,_,he⟩ := descend n
  linarith only [he,(div_lt_iff₀ (sq_pos_of_pos ht)).mp hn,D_nonneg u]

theorem stable (h₁ : Attainment) (h₂ : SixCopy) (h₃ : TwoCopy)
    {g : PlaneH} (hg : ‖g‖ = 1) (hd : D g < 29/200) :
    ∃ (a : ℂ) (G : PlaneH), Width a G ∧ 67/100 < overlap g G ∧
      29/66*(1-overlap g G) ≤ D g := by
  obtain ⟨a,G,hG,hb,h⟩ := get_row h₁ h₂ h₃ hg hd
  have hm : 67/100 < overlap g G := by
    apply lt_of_not_ge
    intro hle
    exact hd.not_ge (no_small h₁ h₂ h₃ hg (fun hp => (hb hp).trans hle))
  exact ⟨a,G,hG,hm,h.high hm (overlap_le hg hG.1)⟩

theorem stable_head (h₁ : Attainment) (h₂ : SixCopy) (h₃ : TwoCopy)
    {F : H} {ι : Type} (d : Decomposition F ι)
    (hd : 1 - d.headPlane < 29/200) : d.StablePlane := by
  rw [← deficit_head d] at hd
  obtain ⟨a,G,hG,_,he⟩ := stable h₁ h₂ h₃ (d.plane.norm_eq_one (.inl ())) hd
  rw [deficit_head d] at he
  exact ⟨a,G,hG,he⟩

end Strichartz.Free.Stability
