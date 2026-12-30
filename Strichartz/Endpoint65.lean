module

public import Strichartz.Weights65
import all Strichartz.Weights65
public import Strichartz.LocalScalarInteger55
import all Strichartz.LocalScalarInteger55
public import Strichartz.LocalReflection44
import all Strichartz.LocalReflection44

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/- The one-orbit proof supplies only a single field. All the other
arrays in the integer certificate are determined by its entries. -/
namespace Strichartz.Short65
open Finset Med Med.Finite30 Med.Resolvent32 Med.Local44 Free.Stability.Hermite
set_option maxRecDepth 16000
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 1500

def scaleN := 1000000000000000000000000000000000
def half := 500000000000000000000

def atEnds (a b i j : ℕ) : ℕ :=
  if i=0 ∧ j=0 ∨ i=a ∧ j=b then 1 else 0

def first (a b : ℕ) : Points a b := (0,0)
def lastPt (a b : ℕ) : Points a b := (Fin.last a,Fin.last b)
def chi (a b : ℕ) (i : Points a b) := atEnds a b i.1 i.2

theorem ends_eq (a b : ℕ) (i : Points a b) :
    chi a b i = if i=first a b ∨ i=lastPt a b then 1 else 0 := by
  simp only [chi,atEnds,first,lastPt,Prod.ext_iff,Fin.ext_iff,Fin.val_zero,Fin.val_last]

theorem mass_ends (a b : ℕ) (ha : 0 < a) :
    2 = ∑ i : Points a b, Med.Resolvent32.p a b i * chi a b i := by
  have ne : first a b ≠ lastPt a b := by
    simp [first,lastPt,Prod.ext_iff,Fin.ext_iff,ha.ne]
  have h (i : Points a b) : chi a b i =
      (if i=first a b then 1 else 0) + (if i=lastPt a b then 1 else 0) := by
    rw [ends_eq]
    by_cases hi : i=first a b
    · simp [hi,ne]
    · simp [hi]
  simp [h,mul_add,mul_ite,sum_add_distrib]
  simp [Med.Resolvent32.p,first,lastPt]

theorem feat (a b : ℕ) (i : Points a b) (r : Col a b) (h : chi a b i ≠ 0) :
    f a b i r = f a b (first a b) r := by
  rw [ends_eq] at h
  by_cases he : i=first a b ∨ i=lastPt a b
  · rcases he with rfl|rfl
    · rfl
    · exact feature_reflection a b (first a b) r
  exact (h (if_neg he)).elim

theorem wt_else (a b i j : ℕ) (ne : ¬(i=0 ∧ j=0 ∨ i=a ∧ j=b)) :
    (wt a b i j : ℤ) = fastCost (row 0) a b i j := by
  by_cases h : valid i j ∧ valid (a-i) (b-j)
  · exact (wt_good a b i j h).2
  · simp [wt_eq, fastCost,h,ne]

theorem test_pos (a b : ℕ) (hf : 0 < fastFee (row 0) a b) :
    tests a b (fastCost (row 0) a b) = true := by
  apply List.all_eq_true.mpr
  intro i _
  apply List.all_eq_true.mpr
  intro j _
  apply decide_eq_true
  intro ok'
  by_cases h : i=0 ∧ j=0 ∨ i=a ∧ j=b
  · simpa only [fastCost,if_pos h] using hf
  · obtain ⟨hpos,hw⟩ := wt_good a b i j (show valid i j ∧ valid (a-i) (b-j) by tauto)
    rw [← hw]
    exact_mod_cast hpos

theorem den_eq (a b i j : ℕ) :
    den a b i j = if i=0 ∧ j=0 ∨ i=a ∧ j=b then half
      else Med.mass - delta (fastCost (row 0) a b i j) := by
  simp only [den,Bool.cond_eq_ite,Bool.or_eq_true,Bool.and_eq_true,Nat.beq_eq]
  by_cases h : i=0 ∧ j=0 ∨ i=a ∧ j=b
  · rw [if_pos h, if_pos h]; rfl
  rw [if_neg h,if_neg h,← wt_else a b i j h]
  by_cases h0 : wt a b i j = 0
  · rw [if_pos h0,h0]
    simp [delta,Med.mass]
  · have hw : 0 < (wt a b i j : ℤ) := by omega
    rw [if_neg h0,delta,if_pos hw,Int.toNat_natCast]
    rfl

theorem diff_sq (x y : ℕ) : ((diff x y ^ 2 : ℕ) : ℤ) = ((x:ℤ)-y)^2 := by
  change ((((x-y)+(y-x))^2:ℕ):ℤ) = _
  rcases le_total x y with h|h
  · rw [Nat.sub_eq_zero_of_le h,zero_add,Nat.cast_pow,Nat.cast_sub h]
    ring
  · rw [Nat.sub_eq_zero_of_le h,add_zero,Nat.cast_pow,Nat.cast_sub h]

def fieldN (u : List ℕ) (i j : ℕ) : ℤ := read u i j
def mainN (a b M : ℕ) (u : List ℕ) (i : Points a b) : ℤ :=
  (M:ℤ)*chi a b i - integerOp a b (fieldN u) i.1 i.2

theorem sq_eq (a b M : ℕ) (u : List ℕ) (hab : b ≤ a) (i : Points a b) :
    (hsq a b M u i.1 i.2 : ℤ) = mainN a b M u i * mainN a b M u i := by
  have edgeEq (k l : ℕ) :
      (bif (Nat.beq k 0 && Nat.beq l 0) || (Nat.beq k a && Nat.beq l b) then M else 0)
      = M * atEnds a b k l := by
    simp only [Bool.cond_eq_ite,Bool.or_eq_true,Bool.and_eq_true,Nat.beq_eq,atEnds,mul_ite,mul_one,mul_zero]
  simp only [hsq,edgeEq]
  rw [show ∀ m : ℕ, Nat.pow m 2 = m^2 from fun _ => rfl, diff_sq]
  simp only [Nat.add_eq,Nat.mul_eq,Nat.sub_eq, Nat.cast_add,Nat.cast_mul,
    Nat.cast_sub hab, mainN,chi,integerOp,fieldN]
  ring

def charge (a b : ℕ) (i : Points a b) :=
  scaleN * Med.Resolvent32.p a b i / den a b i.1 i.2 + 1

theorem box_sum (a b : ℕ) (g : ℕ → ℕ → ℕ) :
    sn (a+1) (fun i => sn (b+1) (g i)) = ∑ i : Points a b, g i.1 i.2 := by
  rw [Fintype.sum_prod_type]
  simp only [sn_eq, Fin.sum_univ_eq_sum_range]
  exact (Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ range (b+1), g i j) (a+1)).symm

theorem den_pos (a b M ca cb : ℕ) (u : List ℕ)
    (h : block a b M ca cb u < 2^1000) (i : Points a b) : 0 < den a b i.1 i.2 := by
  have hlt := lt_of_le_of_lt
    (sn_le (a+1) (b+1) (single a b M ca cb u) i.1 i.2 i.1.isLt i.2.isLt) h
  by_contra! h'
  have hd := Nat.eq_zero_of_le_zero h'
  simp only [single,Bool.cond_eq_ite,Nat.beq_eq,if_pos hd,lt_self_iff_false] at hlt

theorem sum_eq (a b M ca cb : ℕ) (u : List ℕ) (hab : b ≤ a)
    (hca : binCheck a ca = true) (hcb : binCheck b cb = true)
    (h : block a b M ca cb u < 2^1000) :
    Med.Local55.ipair a b (charge a b) (mainN a b M u) (mainN a b M u) =
      (block a b M ca cb u : ℤ) := by
  rw [block,box_sum, Nat.cast_sum]
  unfold Med.Local55.ipair
  apply sum_congr rfl
  intro i _
  have hd := den_pos a b M ca cb u h i
  have cc : single a b M ca cb u i.1 i.2 =
      (scaleN*dig ca i.1*dig cb i.2 / den a b i.1 i.2 + 1) * hsq a b M u i.1 i.2 := by
    simp only [single,Bool.cond_eq_ite,Nat.beq_eq,if_neg hd.ne']
    rfl
  rw [cc, digits _ _ hca _ (Nat.le_of_lt_succ i.1.isLt),
    digits _ _ hcb _ (Nat.le_of_lt_succ i.2.isLt), mul_assoc scaleN,
    Nat.cast_mul,sq_eq _ _ _ _ hab, mul_assoc]
  rfl

theorem endpoint (a b M ca cb q β z : ℕ) (u : List ℕ)
    (hca : binCheck a ca = true) (hcb : binCheck b cb = true)
    (hs : block a b M ca cb u = z)
    (hn : 0<a ∧ b≤a ∧ 0<M ∧ 0<β ∧ q*β ≤ scaleN*2 ∧ z<2^1000 ∧ z≤M^2*β ∧
      0 < fastFee (row 0) a b ∧ half + delta (fastFee (row 0) a b) = Med.mass+q) :
    (row 0).Rect a b := by
  obtain ⟨ha,hab,hM,hb,hq,hz,hcost,hfee,hsplit⟩ := hn
  have small := hs.trans_lt hz
  apply rect_of_contra (row 0) (checked 0 (by decide)) a b (test_pos _ _ hfee)
  let d := fun i : Points a b => den a b i.1 i.2
  let full := fun i j => delta (fastCost (row 0) a b i j)
  refine Med.Local55.integer_certificate (E := Fin 0) a b Med.mass M scaleN full d (charge a b)
    (chi a b) (mainN a b M u) (fun _ _ => 0) (fun _ _ => 0)
    (first a b) (fun _ => first a b) (fieldN u) (fun _ _ _ => 0)
    β 2 q (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
    hM (by decide) (fun _ => Nat.succ_pos _) ?_ (by intro e; exact Fin.elim0 e) hb
    (by intro e; exact Fin.elim0 e) hq (mass_ends a b ha) (by intro e; exact Fin.elim0 e)
    (feat a b) (by intro e; exact Fin.elim0 e) ?_ ?_ (by intro e; exact Fin.elim0 e)
    (by intro e; exact Fin.elim0 e) (by intro e; exact Fin.elim0 e) ?_ ?_
  · intro i
    rw [mul_comm (charge a b i)]
    exact (Nat.lt_mul_div_succ _ (den_pos a b M ca cb u small i)).le
  · intro i
    simp only [d,den_eq,full,chi,atEnds,zero_mul,Finset.sum_const_zero,add_zero]
    by_cases hx : i.1.val=0 ∧ i.2.val=0 ∨ i.1.val=a ∧ i.2.val=b
    · simp only [if_pos hx,fastCost,mul_one]
      exact hsplit
    · have ht := den_pos a b M ca cb u small i
      rw [den_eq,if_neg hx] at ht
      rw [if_neg hx,if_neg hx,mul_zero,add_zero]
      exact Nat.sub_add_cancel (by omega)
  · intro i
    simp [mainN]
  · simp
  · rw [sum_eq a b M ca cb u hab hca hcb small,hs]
    simpa using (show (z : ℤ) ≤ (M:ℤ)^2 * β by exact_mod_cast hcost)

#print axioms endpoint
end Strichartz.Short65
