module

public import Strichartz.Finite31AnalyticBinCache
import all Strichartz.Finite31AnalyticBinCache
public import Strichartz.Finite30TraceBatch
import all Strichartz.Finite30TraceBatch
public import Strichartz.MedInt
import all Strichartz.MedInt

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Direct integer Gram certificates for middle degrees. The square roots
in the normalized columns cancel under a diagonal change of variables.
Candidate matrices and elimination traces are checked separately. -/
namespace Strichartz.Med.Finite31
open Free.Stability.Hermite Finite30

theorem packedK_eq_kZ31 (n i r : ℕ) :
    packedK n i r = Medium.kZ n i r := by
  rw [packedK_eq]
  apply Int.cast_injective (α:=ℝ)
  rw [Medium.kZ_cast]
  have hc : choose = Nat.choose := funext fun n => funext (choose_eq n)
  rw [hc,relation_eq]

def integerGram31 (a b : ℕ) (ca cb : List ℕ) (wa wb : List ℤ)
    (c : ℕ → ℕ → ℕ) (r t : Medium.Col a b) : ℤ :=
  (if r=t then (↑(mass * 2^(a+b) * tableChoose a ca r * tableChoose b cb r):ℤ)
    else 0) -
    Medium.total (a+1) fun i => Medium.total (b+1) fun j =>
      (↑(c i j * tableChoose a ca i * tableChoose b cb j):ℤ) *
        (tableK a wa i r * tableK b wb j r) *
        (tableK a wa i t * tableK b wb j t)

theorem integerGram31_eq (a b : ℕ) (ca cb : List ℕ) (wa wb : List ℤ)
    (ha : chooseTableCheck a ca=true) (hb : chooseTableCheck b cb=true)
    (hwa : wordTableCheck a wa=true) (hwb : wordTableCheck b wb=true)
    (c : ℕ → ℕ → ℕ) :
    integerGram31 a b ca cb wa wb c = Medium.M a b mass (fun i => c i.1 i.2) := by
  funext r t
  simp only [integerGram31,Medium.M,tableChoose_eq a ca ha,
    tableChoose_eq b cb hb,tableK_eq a wa hwa,tableK_eq b wb hwb,
    packedK_eq_kZ31,choose_eq,Nat.choose_eq_fast_choose]

theorem rect_of_integer_trace31 (r : Row) (hr : r.check=true) (a b : ℕ)
    (M : Bareiss.ZMat (Medium.Col a b)) (ps : List (Medium.Col a b))
    (ht : tests a b (fastCost r a b)=true)
    (he : M = Medium.M a b mass (fun i => delta (costInt r a b i.1 i.2)))
    (hm : Bareiss.run M 1 ps=true) : r.Rect a b := by
  have hp := Bareiss.sound hm (by norm_num : (0:ℤ)<1) (by norm_num : (0:ℤ)<1)
  have hc : Medium.Contra a b mass (fun i => delta (costInt r a b i.1 i.2)) := by
    apply Medium.contra_gram
    rw [he] at hp
    unfold Free.Gauss.RatTest.Positive at hp
    simpa only [Bareiss.lift,Int.cast_one,mul_one,div_one,Rat.cast_intCast,
      Medium.M_cast] using hp
  rw [fastCost_eq,←cost_eq r hr] at ht
  intro f hf
  exact Medium.complex_bound a b (by norm_num [mass]) (fun _ => Nat.cast_nonneg _)
    hc _ _ (covered r a b hr ht f hf)

theorem rect_of_cached_integer_trace31 (r : Row) (hr : r.check=true) (a b : ℕ)
    (ca cb : List ℕ) (wa wb : List ℤ)
    (ha : chooseTableCheck a ca=true) (hb : chooseTableCheck b cb=true)
    (hwa : wordTableCheck a wa=true) (hwb : wordTableCheck b wb=true)
    (M : Bareiss.ZMat (Medium.Col a b)) (ps : List (Medium.Col a b))
    (ht : tests a b (fastCost r a b)=true)
    (he : M = integerGram31 a b ca cb wa wb (fun i j => delta (fastCost r a b i j)))
    (hm : Bareiss.run M 1 ps=true) : r.Rect a b := by
  apply rect_of_integer_trace31 r hr a b M ps ht _ hm
  rw [he,integerGram31_eq a b ca cb wa wb ha hb hwa hwb,fastCost_eq,←cost_eq r hr]

#print axioms rect_of_cached_integer_trace31
end Strichartz.Med.Finite31
