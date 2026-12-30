module

public import Strichartz.Finite30TraceBatch
import all Strichartz.Finite30TraceBatch

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Only the trailing triangular part of a symmetric elimination step
requires arithmetic verification. All earlier entries vanish by construction. -/
namespace Strichartz.Bareiss.Finite31

def trailingTable (n p : ℕ) (v : Array (Array ℤ)) : ZMat (Fin n) := 
  fun i j  => if p ≤ min i.val j.val then
    (v.getD (max i.val j.val) #[]).getD (min i.val j.val) 0 else 0

theorem trailingTable_symm (n p : ℕ) (v : Array (Array ℤ)) (i j : Fin n) :
    trailingTable n p v i j  =  trailingTable n p v j i :=  by
  simp only [trailingTable,min_comm,max_comm]

theorem trailingTable_zero (n p : ℕ) (v : Array (Array ℤ))
    (i j : Fin n) (hi : i.val < p) : trailingTable n p v i j = 0 :=  by
  simp only [trailingTable,if_neg (show ¬p ≤ min i.val j.val by omega)]

def tailIndex {n : ℕ} (p : Fin n) (i : Fin (n-p.val-1)) : Fin n := 
  ⟨p.val+1+i.val,by omega⟩

def lowerIndex {n : ℕ} (p : Fin n) (i : Fin (n-p.val-1))
    (j : Fin (i.val+1)) : Fin n :=  ⟨p.val+1+j.val,by omega⟩

def TailStep {n : ℕ} (M N : ZMat (Fin n)) (p : Fin n) (d : ℤ) : Prop := 
  ∀ i : Fin (n-p.val-1), ∀ j : Fin (i.val+1),
    d*N (tailIndex p i) (lowerIndex p i j)  = 
      M p p*M (tailIndex p i) (lowerIndex p i j) -
        M (tailIndex p i) p*M (lowerIndex p i j) p

instance {n : ℕ} (M N : ZMat (Fin n)) (p : Fin n) (d : ℤ) :
    Decidable (TailStep M N p d) :=  by unfold TailStep; infer_instance

theorem TailStep.entry {n : ℕ} {M N : ZMat (Fin n)} {p : Fin n} {d : ℤ}
    (h : TailStep M N p d) (i j : Fin n) (hi : p.val < i.val)
    (hj : p.val < j.val) (hji : j.val ≤ i.val) :
    d*N i j  =  M p p*M i j - M i p*M j p :=  by
  let x : Fin (n-p.val-1) :=  ⟨i.val-p.val-1,by omega⟩
  let y : Fin (x.val+1) :=  ⟨j.val-p.val-1,by dsimp [x]; omega⟩
  have hx : tailIndex p x = i :=  by apply Fin.ext; dsimp [tailIndex,x]; omega
  have hy : lowerIndex p x y = j :=  by apply Fin.ext; dsimp [lowerIndex,y]; omega
  simpa only [hx,hy] using h x y

theorem step_of_tail {n : ℕ} {M N : ZMat (Fin n)} {p : Fin n} {d : ℤ}
    (hp : 0 < M p p) (hd : d ≠ 0)
    (hM : ∀ i j, M i j = M j i) (hN : ∀ i j, N i j = N j i)
    (hMz : ∀ i j, i.val < p.val → M i j = 0)
    (hNz : ∀ i j, i.val ≤ p.val → N i j = 0)
    (h : TailStep M N p d) : FiniteNext.Step M N p d :=  by
  refine ⟨hp,hd,?_⟩
  have ordered (i j : Fin n) (hji : j.val ≤ i.val) :
      d*N i j  =  M p p*M i j - M i p*M j p :=  by
    by_cases hj : j.val < p.val
    · rw [hN i j,hNz j i (by omega),hM i j,hMz j i hj,hMz j p hj]
      ring
    by_cases he : j = p
    · subst j
      rw [hN i p,hNz p i (by omega)]
      ring
    · have hj' : p.val < j.val :=  by
        have hne : j.val ≠ p.val :=  fun e  => he (Fin.ext e)
        omega
      exact h.entry i j (by omega) hj' hji
  intro i j
  by_cases hji : j.val ≤ i.val
  · exact ordered i j hji
  · rw [hN i j,hM i j,mul_comm (M i p) (M j p)]
    exact ordered j i (by omega)

theorem step_tables {n : ℕ} (p : Fin n) (v w : Array (Array ℤ)) (d : ℤ)
    (hp : 0 < trailingTable n p.val v p p) (hd : d ≠ 0)
    (h : TailStep (trailingTable n p.val v) (trailingTable n (p.val+1) w) p d) :
    FiniteNext.Step (trailingTable n p.val v) (trailingTable n (p.val+1) w) p d := 
  step_of_tail hp hd (trailingTable_symm n p.val v)
    (trailingTable_symm n (p.val+1) w)
    (fun i j hi  => trailingTable_zero n p.val v i j hi)
    (fun i j hi  => trailingTable_zero n (p.val+1) w i j (by omega)) h

#print axioms step_tables
end Strichartz.Bareiss.Finite31
