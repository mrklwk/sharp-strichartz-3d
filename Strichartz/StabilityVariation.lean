module

public import Strichartz.StabilityPair
import all Strichartz.StabilityPair

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! An exact finite step replaces the first variation with a uniform error term
in (28). The coefficient of the trial Gaussian is its complex projection. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Strichartz.Free.Stability
open Gauss ProductL2

def move (g G : PlaneH) (t : ℝ) := g - (t:ℂ) • part g G
def unit (h : PlaneH) := ((‖h‖:ℂ)⁻¹) • h
def slope (g G : PlaneH) := moment g G - 2*overlap g G*D g

private theorem line_norm {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (x y : V) {t : ℝ} (ht : 0 ≤ t) :
    ‖x - (t:ℂ) • y‖^2 = ‖x‖^2 - 2*t*(⟪x,y⟫_ℂ).re + t^2*‖y‖^2 := by
  rw [norm_sub_sq (𝕜 := ℂ),inner_smul_right,norm_smul,Complex.norm_real,Real.norm_of_nonneg ht]
  change ‖x‖^2 - 2*((t:ℂ)*⟪x,y⟫_ℂ).re + (t*‖y‖)^2 = _
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem move_norm {g G : PlaneH} (hg : ‖g‖ = 1) (hG : ‖G‖ = 1) {t : ℝ} (ht : 0 ≤ t) :
    ‖move g G t‖^2 = 1 - 2*t*overlap g G + t^2*overlap g G := by
  have e : (⟪g,part g G⟫_ℂ).re = overlap g G := by
    rw [part,inner_smul_right,mul_comm,← inner_conj_symm G g,Complex.mul_conj,
      Complex.ofReal_re,Complex.normSq_eq_norm_sq]
    rfl
  rw [move,line_norm _ _ ht,hg,one_pow,e,norm_part hG]
  rfl

set_option maxHeartbeats 500000 in
theorem move_Q {g G : PlaneH} {a : ℂ} (hG : Width a G) (t : ℝ) :
    Q (tensor (move g G t) (move g G t)) = Q (tensor g g) - (t:ℂ) • mix g G := by
  have h : Q (tensor (part g G) (part g G)) = 0 := by
    simp only [part,← tensorMap_apply,map_smul,LinearMap.smul_apply]
    simp only [tensorMap_apply,Q_gaussian hG,smul_zero]
  simp only [move,mix,← tensorMap_apply,map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,
    map_add]
  simp only [tensorMap_apply,h,smul_zero,sub_zero,smul_add]
  abel

theorem unit_norm {h : PlaneH} (hh : 0 < ‖h‖) : ‖unit h‖ = 1 := by
  rw [unit,norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hh.le,inv_mul_cancel₀ hh.ne']

theorem unit_D {h : PlaneH} (hh : 0 < ‖h‖) :
    D (unit h) * (‖h‖^2)^2 = D h := by
  rw [D,unit,← tensorMap_apply,map_smul,map_smul,map_smul,LinearMap.smul_apply,tensorMap_apply,
    map_smul,norm_smul,norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hh.le,D]
  field_simp

theorem move_D {g G : PlaneH} {a : ℂ} (hG : Width a G) {t : ℝ} (ht : 0 ≤ t) :
    D (move g G t) = D g - 2*t*moment g G + t^2*‖mix g G‖^2 := by
  rw [D,move_Q hG,line_norm _ _ ht]
  rfl

private theorem scalar_step {d d' m a e r t : ℝ}
    (hd : 0 ≤ d) (hm : 0 ≤ m) (ht : 0 < t) (hp : 0 < r) (hr : r ≤ 1)
    (he : e ≤ 4) (hv : r = 1 - 2*t*m + t^2*m)
    (hs : 3*t ≤ a - 2*m*d) (hf : d'*r^2 = d - 2*t*a + t^2*e) :
    d' + t^2 ≤ d := by
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hp)
  have hr' : 1-4*t*m ≤ r^2 := by
    linarith only [sq_nonneg (r-1),hv,mul_nonneg (sq_nonneg t) hm]
  have h2 : r^2 ≤ 1 := pow_le_one₀ hp.le hr
  linarith only [hf,mul_le_mul_of_nonneg_left hr' hd,mul_le_mul_of_nonneg_left he (sq_nonneg t),
    mul_le_mul_of_nonneg_left hs ht.le,mul_le_mul_of_nonneg_left h2 (sq_nonneg t),sq_nonneg t]

def below (g : PlaneH) (r : ℝ) : Prop := ∀ {a : ℂ} {p : PlaneH}, Width a p → overlap g p ≤ r

private theorem below_step {g G : PlaneH} (hg : ‖g‖ = 1) (hG : ‖G‖ = 1)
    (hb : below g (2/5)) {t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1/100)
    (hn : 98/100 ≤ ‖move g G t‖^2) :
    below (unit (move g G t)) (67/100) := by
  intro a p hp
  have h₁ : ‖⟪g,p⟫_ℂ‖ ≤ 65/100 := by
    have h := hb hp
    unfold overlap at h
    nlinarith only [h]
  have h₂ : ‖⟪part g G,p⟫_ℂ‖ ≤ 1 := by
    refine (norm_inner_le_norm _ _).trans ?_
    rw [hp.1,mul_one]
    exact part_bound hg hG
  have h₃ : ‖⟪move g G t,p⟫_ℂ‖ ≤ 66/100 := by
    rw [move,inner_sub_left,inner_smul_left]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul,Complex.norm_conj,Complex.norm_real,Real.norm_of_nonneg ht.le]
    linarith only [h₁,mul_le_mul_of_nonneg_left h₂ ht.le,ht₁]
  rw [overlap,unit,inner_smul_left,norm_mul,Complex.norm_conj,norm_inv,Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg _),mul_pow,inv_pow,inv_mul_le_iff₀ (by linarith only [hn])]
  linarith only [pow_le_pow_left₀ (norm_nonneg _) h₃ 2,hn]

theorem decrease {g G : PlaneH} {a : ℂ} (hg : ‖g‖ = 1) (hG : Width a G)
    (hb : below g (2/5)) {t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1/100)
    (hs : 3*t ≤ slope g G) :
    ∃ u : PlaneH, ‖u‖ = 1 ∧ below u (67/100) ∧ D u + t^2 ≤ D g := by
  have hm : 0 ≤ overlap g G := sq_nonneg _
  have he := move_norm hg hG.1 ht.le
  have hl : 98/100 ≤ ‖move g G t‖^2 := by
    linarith only [he,mul_le_mul_of_nonneg_left (overlap_le hg hG.1) ht.le,
      ht₁,mul_nonneg (sq_nonneg t) hm]
  have hu : ‖move g G t‖^2 ≤ 1 := by
    have hh : t^2 ≤ 2*t := by nlinarith only [ht,ht₁]
    linarith only [he,mul_le_mul_of_nonneg_right hh hm]
  have hn : 0 < ‖move g G t‖ := by nlinarith only [hl,norm_nonneg (move g G t)]
  refine ⟨_,unit_norm hn,below_step hg hG.1 hb ht ht₁ hl,?_⟩
  apply scalar_step (D_nonneg g) hm ht (sq_pos_of_pos hn) hu
      (e := ‖mix g G‖^2) (a := moment g G) _ he hs
  · rw [unit_D hn,move_D hG ht.le]
  · exact (pow_le_pow_left₀ (norm_nonneg _) (mix_bound hg hG.1) 2).trans (by norm_num)

end Strichartz.Free.Stability
