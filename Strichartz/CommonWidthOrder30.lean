module

public import Strichartz.CommonChirpWidth29
import all Strichartz.CommonChirpWidth29

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Ordering two positive real widths by a common operation. The
inversion is the composition of a chirp, a free-time shift, and a chirp;
this file proves only the exact width algebra of that composition. -/
noncomputable section
namespace Strichartz.Free.Gauss.CommonChirp

def inverseChain (w : ℂ) : ℂ :=
  (w+Complex.I)/(1+Complex.I*(w+Complex.I))+Complex.I

theorem inverseChain_denominator {w : ℂ} (hw : w≠0) :
    1+Complex.I*(w+Complex.I)≠0 := by
  have he : 1+Complex.I*(w+Complex.I)=Complex.I*w := by
    linear_combination Complex.I_sq
  rw [he]
  exact mul_ne_zero Complex.I_ne_zero hw

theorem inverseChain_eq {w : ℂ} (hw : w≠0) : inverseChain w=w⁻¹ := by
  have hd := inverseChain_denominator hw
  unfold inverseChain
  have he : 1+Complex.I*(w+Complex.I)=Complex.I*w := by
    linear_combination Complex.I_sq
  rw [he]
  field_simp
  linear_combination w*Complex.I_sq

def orient (flip : Bool) (w : ℂ) : ℂ := if flip then inverseChain w else w

theorem positive_widths_ordered {r s : ℝ} (hr : 0<r) (hs : 0<s) :
    ∃ (flip : Bool) (R S : ℝ), 0<S ∧ S≤R ∧
      orient flip (r:ℂ)=(R:ℂ) ∧ orient flip (s:ℂ)=(S:ℂ) := by
  by_cases h : s≤r
  · exact ⟨false,r,s,hs,h,rfl,rfl⟩
  · have hrs : r≤s := (lt_of_not_ge h).le
    refine ⟨true,r⁻¹,s⁻¹,inv_pos.mpr hs,inv_anti₀ hr hrs,?_,?_⟩
    · simp only [orient,if_true,inverseChain_eq (by exact_mod_cast hr.ne' : (r:ℂ)≠0),
        Complex.ofReal_inv]
    · simp only [orient,if_true,inverseChain_eq (by exact_mod_cast hs.ne' : (s:ℂ)≠0),
        Complex.ofReal_inv]

theorem common_ordered_real_widths {a b : ℂ} (ha : 0<a.re) (hb : 0<b.re) :
    ∃ (κ τ : ℝ) (flip : Bool) (R S : ℝ), 0<S ∧ S≤R ∧
      orient flip ((a-Complex.I*κ)/(1+2*Complex.I*τ*(a-Complex.I*κ)))=(R:ℂ) ∧
      orient flip ((b-Complex.I*κ)/(1+2*Complex.I*τ*(b-Complex.I*κ)))=(S:ℂ) ∧
      1+2*Complex.I*τ*(a-Complex.I*κ)≠0 ∧
      1+2*Complex.I*τ*(b-Complex.I*κ)≠0 := by
  obtain ⟨κ,τ,r,s,hr,hs,hea,heb,hda,hdb⟩ := common_positive_real_widths ha hb
  obtain ⟨flip,R,S,hS,hSR,hR',hS'⟩ := positive_widths_ordered hr hs
  exact ⟨κ,τ,flip,R,S,hS,hSR,by rw [hea]; exact hR',by rw [heb]; exact hS',hda,hdb⟩

end Strichartz.Free.Gauss.CommonChirp
