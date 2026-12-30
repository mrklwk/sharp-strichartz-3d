module

public import Strichartz.OscEntryFactor
import all Strichartz.OscEntryFactor
public import Strichartz.BasisPolar
import all Strichartz.BasisPolar

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Extracted circular coefficients in signed radial coordinates.
The occupied slots with opposite angular frequencies cannot pair. On each
angular block the two radial signs cancel those of the lowering terms. -/
noncomputable section
open Finset Real
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Gauss.Signed.Coordinates
open Projection.Schur (V Mode)

theorem extract_swap (p r : ℂ) (i j k l : ℕ) :
    extract p r i j k l = extract p r j i l k := by
  have hf : (i.factorial:ℝ)*j.factorial*k.factorial*l.factorial =
      (j.factorial:ℝ)*i.factorial*l.factorial*k.factorial := by ring
  rw [extract,extract,hf,min_comm i j,min_comm k l]
  congr 1
  refine sum_congr rfl fun h _ => sum_congr rfl fun g _ => ?_
  simp only [and_comm,Nat.add_comm (i-h) (j-h),mul_comm (↑(i-h).factorial:ℂ) (↑(j-h).factorial:ℂ)]

theorem extract_off (p r : ℂ) (i j k l : ℕ) (hne : i+l ≠ j+k) :
    extract p r i j k l = 0 := by
  rw [extract]
  refine mul_eq_zero_of_right _ (sum_eq_zero fun h hh => sum_eq_zero fun g hg => ?_)
  rw [mem_range_succ_iff] at hh hg
  exact if_neg (by omega)

private def slot (i l : ℕ) (s : Fin 2) := if s = 0 then (i+l,i) else (i,i+l)

private theorem slot_off (i l j k : ℕ) (s t : Fin 2)
    (hs : ¬(l = 0 ∧ s = 1)) (ht : ¬(k = 0 ∧ t = 1)) (hne : ¬(l=k ∧ s=t)) :
    (slot i l s).1 + (slot j k t).2 ≠ (slot i l s).2 + (slot j k t).1 := by
  unfold slot
  split <;> split <;> dsimp only <;> omega

private theorem extract_slot (p : ℝ) {r : ℂ} (hr : ‖r‖ = 1)
    (i l j k : ℕ) (s t : Fin 2) (hs : ¬(l = 0 ∧ s = 1)) (ht : ¬(k = 0 ∧ t = 1)) :
    extract (↑p) r (slot i l s).1 (slot i l s).2 (slot j k t).1 (slot j k t).2 =
    if l=k ∧ s=t then (-conj r)^i * (-r)^j * ↑(V p l i j) else 0 := by
  split
  next he =>
    rcases he with ⟨rfl,rfl⟩
    unfold slot
    split
    · exact extract_positive p hr l i j
    · exact (extract_swap (↑p) r i (i+l) j (j+l)).trans (extract_positive p hr l i j)
  next he => exact extract_off _ _ _ _ _ _ (slot_off i l j k s t hs ht he)

variable {a : ℂ} {P : PlaneH} {hp : Width a P} (w : Coordinates hp)

private theorem slot_polar (i l : ℕ) (s : Fin 2) (hs : ¬(l=0 ∧ s=1)) :
    w.polar (slot i l s) = (-1:ℂ)^i • w.modes (i,l,s) := by
  have h : Angular.cart (Angular.index (i,l,s)) = slot i l s := by
    by_cases hzero : s = 0 <;> simp [Angular.cart,Angular.index,slot,hzero] <;> omega
  have h' : min (slot i l s).1 (slot i l s).2 = i := by
    unfold slot
    split <;> dsimp only <;> omega
  rw [polar,h',← h,Equiv.symm_apply_apply,Angular.place_index _ hs]

theorem modes_entry (L : PlaneH →L[ℂ] PlaneH) {r : ℂ} (hr : ‖r‖ = 1)
    (hL : ∀ i j k l, ⟪w.polar (i,j),L (w.polar (k,l))⟫_ℂ = extract (↑Projection.Schur.q) r i j k l)
    (i l j k : ℕ) (s t : Fin 2) (hs : ¬(l=0 ∧ s=1)) (ht : ¬(k=0 ∧ t=1)) :
    ⟪w.modes (i,l,s),L (w.modes (j,k,t))⟫_ℂ =
      if l=k ∧ s=t then conj r ^ i * r ^ j * ↑(V Projection.Schur.q l i j) else 0 := by
  have h := hL (slot i l s).1 (slot i l s).2 (slot j k t).1 (slot j k t).2
  rw [Prod.mk.eta,Prod.mk.eta,w.slot_polar i l s hs,w.slot_polar j k t ht,
    map_smul,inner_smul_left,inner_smul_right,map_pow,map_neg,map_one,
    extract_slot Projection.Schur.q hr i l j k s t hs ht] at h
  apply mul_left_cancel₀ (show (-1:ℂ)^j ≠ 0 by simp)
  apply mul_left_cancel₀ (show (-1:ℂ)^i ≠ 0 by simp)
  rw [h]
  split
  · rw [neg_pow,neg_pow]; ring
  · simp

theorem mode_entry (L : PlaneH →L[ℂ] PlaneH) {r : ℂ} (hr : ‖r‖ = 1)
    (hL : ∀ i j k l, ⟪w.polar (i,j),L (w.polar (k,l))⟫_ℂ = extract (↑Projection.Schur.q) r i j k l)
    (d e : Mode) (hd : ¬(d.2.1=0 ∧ d.2.2=1)) (he : ¬(e.2.1=0 ∧ e.2.2=1)) :
    ⟪w.modes d,L (w.modes e)⟫_ℂ =
      if d.2.1=e.2.1 ∧ d.2.2=e.2.2 then
        conj r ^ d.1 * r ^ e.1 * ↑(V Projection.Schur.q d.2.1 d.1 e.1) else 0 :=
  w.modes_entry L hr hL d.1 d.2.1 e.1 e.2.1 d.2.2 e.2.2 hd he

end Strichartz.Free.Gauss.Signed.Coordinates
