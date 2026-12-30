module

public import Strichartz.Weights65
import all Strichartz.Weights65

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Short65
open Finset Med Med.Finite30 Med.Finite31 Free.Stability.Hermite
set_option maxRecDepth 16000
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 1500

def checkK (n b : ℕ) (k : List ℕ) (w : List ℤ) :=
  (List.range (n+1)).all (fun s =>
    decide ((getw k s : ℤ) = (tableK n w s b)^2))

theorem kval (n b : ℕ) (k : List ℕ) (w : List ℤ) (hw : wordTableCheck n w = true)
    (hc : checkK n b k w = true) (s : ℕ) (hs : s ≤ n) :
    (getw k s : ℤ) = (packedK n s b)^2 := by
  rw [← tableK_eq n w hw]
  exact of_decide_eq_true (List.all_eq_true.mp hc s (List.mem_range.mpr (by omega)))

theorem col_term (a b ca cb : ℕ) (k : List ℕ) (i j : ℕ) :
    colCell a b ca cb k i j =
    if wt a b i j = 0 then 0 else
    if wt a b i j ≤ Med.mass then 2^1200 else
      2*dig ca i*dig cb j*getw k (i+j)*(Med.mass^2/(wt a b i j-Med.mass)+1) := by
  simp only [colCell,Bool.cond_eq_ite,Nat.beq_eq,Nat.ble_eq]
  rfl

theorem column (a b ca cb z : ℕ) (k : List ℕ) (w : List ℤ)
    (hca : binCheck a ca = true) (hcb : binCheck b cb = true)
    (hs : colSum a b ca cb k = z)
    (hw : wordTableCheck (a+b) w = true)
    (hk : checkK (a+b) b k w = true)
    (ht : 15 ≤ a+b ∧ z < 2^1200 ∧ 0 < fastFee (row 0) a b ∧
      let d : ℤ := 2^(a+b)
      let g : ℤ := d-2*(Med.choose (a+b) b:ℤ)
      let m : ℤ := Med.mass
      (m-fastFee (row 0) a b)*(g*d*m+z) ≤ g*g*m*m ∧ fastFee (row 0) a b ≤ m) :
    (row 0).Rect a b := by
  obtain ⟨hn, hz, hpos,ht⟩ := ht
  have vr (i j : ℕ) (hi : i<a+1) (hj : j<b+1)
      (hv : valid i j ∧ valid (a-i) (b-j)) : Med.mass < wt a b i j := by
    have tt := lt_of_le_of_lt (sn_le _ _ (colCell a b ca cb k) i j hi hj) (hs.trans_lt hz)
    have hd := (wt_good a b i j hv).1
    rw [col_term, if_neg hd.ne'] at tt
    by_contra! hh
    rw [if_pos hh] at tt
    exact (lt_irrefl _ tt)
  have valid' : validColumn a b (fastCost (row 0) a b) = true := by
    apply List.all_eq_true.mpr
    intro i hi
    apply List.all_eq_true.mpr
    intro j hj
    apply decide_eq_true
    intro hv
    rw [← (wt_good a b i j hv).2]
    exact_mod_cast vr i j (List.mem_range.mp hi) (List.mem_range.mp hj) hv
  have total : (sumI (a+1) fun i => sumI (b+1) fun j =>
      colPart packedBin a b (fastCost (row 0) a b) i j) = z := by
    rw [← hs, colSum]
    simp only [sumI_eq,sn_eq, Nat.cast_sum]
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro j hj
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    rw [col_term,colPart]
    by_cases hv : valid i j ∧ valid (a-i) (b-j)
    · have hd := (wt_good a b i j hv).1
      have hl := vr i j hi' hj' hv
      rw [if_pos hv,if_neg hd.ne',if_neg (not_le_of_gt hl),← (wt_good a b i j hv).2]
      have pos : 0 < (wt a b i j:ℤ) - Med.mass := by omega
      rw [digits _ _ hca _ (by omega), digits _ _ hcb _ (by omega)]
      have hd' : delta ((wt a b i j:ℤ) - Med.mass) = Med.mass^2/(wt a b i j-Med.mass)+1 := by
        rw [delta,if_pos pos]
        have h' : ((wt a b i j:ℤ) - Med.mass).toNat = wt a b i j-Med.mass := by omega
        rw [h']
      rw [hd']
      simp only [packedBin,Med.choose_eq,Nat.cast_mul,Nat.cast_ofNat,
        kval _ _ k w hw hk (i+j) (by omega)]
    · rw [if_neg hv, wt_eq, if_neg hv, if_pos rfl, Nat.cast_zero]
  have colOK : col packedBin a b (fastFee (row 0) a b) (fastCost (row 0) a b) = true := by
    unfold col
    rw [valid', Bool.true_and]
    apply decide_eq_true
    rw [total]
    exact ht
  rw [fastCost_eq,fastFee_eq] at colOK
  rw [fastFee_eq] at hpos
  have hr := checked 0 (by decide)
  apply central_sound (row 0) a b 208 hr hn
  rw [central_packed _ hr]
  exact Bool.and_eq_true_iff.mpr ⟨tests_of_column _ _ _ _ hpos colOK,
    Bool.or_eq_true_iff.mpr (Or.inl colOK)⟩

#print axioms column
end Strichartz.Short65
