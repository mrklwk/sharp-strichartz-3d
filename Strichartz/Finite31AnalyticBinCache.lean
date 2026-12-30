module

public import Strichartz.Finite31AnalyticPackedCache
import all Strichartz.Finite31AnalyticPackedCache
public import Strichartz.Finite30DegreeCentral
import all Strichartz.Finite30DegreeCentral

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Checked binomial rows and a cached scalar-column certificate. -/
namespace Strichartz.Med.Finite31
open Finite30 Free.Stability.Hermite
set_option maxHeartbeats 1000000

def chooseValue (v : List ℕ) (k : ℕ) := v[k]?.getD 0

def chooseTableCheck (n : ℕ) (v : List ℕ) : Bool :=
  decide (v.length=n+1) && decide (chooseValue v 0=1) &&
    (List.range n).all (fun k => decide (
      chooseValue v (k+1)*(k+1)=chooseValue v k*(n-k)))

theorem choose_unique (n : ℕ) (v : ℕ → ℕ) (h0 : v 0=1)
    (hs : ∀ k<n,v (k+1)*(k+1)=v k*(n-k)) :
    ∀ k≤n,v k=n.choose k := by
  intro k
  induction k with
  | zero => simpa using h0
  | succ k ih =>
    intro hk
    have h := hs k (by omega)
    rw [ih (by omega)] at h
    have h' := h.trans (Nat.choose_succ_right_eq n k).symm
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0<k+1) h'

theorem chooseTable_sound (n : ℕ) (v : List ℕ)
    (h : chooseTableCheck n v=true) :
    ∀ k≤n,chooseValue v k=n.choose k := by
  simp only [chooseTableCheck,Bool.and_eq_true,decide_eq_true_eq,
    List.all_eq_true,List.mem_range] at h
  apply choose_unique
  · tauto
  · tauto

def tableChoose (n : ℕ) (v : List ℕ) (k : ℕ) :=
  if k≤n then chooseValue v k else 0

theorem tableChoose_eq (n : ℕ) (v : List ℕ)
    (h : chooseTableCheck n v=true) (k : ℕ) : tableChoose n v k=choose n k := by
  rw [choose_eq]
  by_cases hk : k≤n
  · simp [tableChoose,hk,chooseTable_sound n v h k hk]
  · simp [tableChoose,hk,Nat.choose_eq_zero_of_lt (by omega : n<k)]

def cachedBin (a b n : ℕ) (ca cb cn : List ℕ) (w : List ℤ) : Bin where
  C := fun d k => if d=a then tableChoose a ca k else
    if d=b then tableChoose b cb k else
    if d=n then tableChoose n cn k else choose d k
  K := fun d i r => if d=n then tableK n w i r else packedK d i r

theorem cachedBin_eq (a b n : ℕ) (ca cb cn : List ℕ) (w : List ℤ)
    (ha : chooseTableCheck a ca=true) (hb : chooseTableCheck b cb=true)
    (hn : chooseTableCheck n cn=true) (hw : wordTableCheck n w=true) :
    cachedBin a b n ca cb cn w=packedBin := by
  change Bin.mk _ _=Bin.mk _ _
  congr 1
  · funext d k
    by_cases hda : d=a
    · subst d; simp [tableChoose_eq a ca ha]
    by_cases hdb : d=b
    · subst d; simp [hda,tableChoose_eq b cb hb]
    by_cases hdn : d=n
    · subst d; simp [hda,hdb,tableChoose_eq n cn hn]
    simp [hda,hdb,hdn]
  · funext d i r
    by_cases hd : d=n
    · subst d; simp [tableK_eq n w hw]
    simp [hd]

def cachedColumnCheck (r : Row) (a b : ℕ) (ca cb cn : List ℕ) (w : List ℤ) : Bool :=
  decide (0<fastFee r a b) &&
    col (cachedBin a b (a+b) ca cb cn w) a b (fastFee r a b) (fastCost r a b)

theorem central_of_cachedColumn (r : Row) (hr : r.check=true) (a b N : ℕ)
    (ca cb cn : List ℕ) (w : List ℤ)
    (ha : chooseTableCheck a ca=true) (hb : chooseTableCheck b cb=true)
    (hn : chooseTableCheck (a+b) cn=true) (hw : wordTableCheck (a+b) w=true)
    (h : cachedColumnCheck r a b ca cb cn w=true) :
    central (bin N) (exportData r) a b=true := by
  have h' := Bool.and_eq_true_iff.mp h
  have he : 0<fee r a b := by
    simpa only [fastFee_eq] using of_decide_eq_true h'.1
  have hc := h'.2
  rw [cachedBin_eq a b (a+b) ca cb cn w ha hb hn hw,fastFee_eq,fastCost_eq] at hc
  rw [central_packed r hr]
  exact Bool.and_eq_true_iff.mpr ⟨tests_of_column r packedBin a b he hc,
    Bool.or_eq_true_iff.mpr (Or.inl hc)⟩

theorem rect_of_cachedColumn (r : Row) (hr : r.check=true) (a b : ℕ)
    (hl : 15≤a+b) (ca cb cn : List ℕ) (w : List ℤ)
    (ha : chooseTableCheck a ca=true) (hb : chooseTableCheck b cb=true)
    (hn : chooseTableCheck (a+b) cn=true) (hw : wordTableCheck (a+b) w=true)
    (h : cachedColumnCheck r a b ca cb cn w=true) : r.Rect a b :=
  central_sound r a b 208 hr hl (central_of_cachedColumn r hr a b 208 ca cb cn w ha hb hn hw h)

end Strichartz.Med.Finite31
