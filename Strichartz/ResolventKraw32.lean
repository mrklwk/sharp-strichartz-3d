module

public import Strichartz.ResolventFrame32
import all Strichartz.ResolventFrame32
public import Strichartz.MedInt
import all Strichartz.MedInt

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The exact Krawtchouk frame used by the Strichartz certificate. -/
noncomputable section
namespace Strichartz.Med.Resolvent32
open Finset Free.Stability.Hermite
open Strichartz.Resolvent32
abbrev Points (a b : ℕ) := Fin (a+1) × Fin (b+1)
abbrev Col (a b : ℕ) := Medium.Col a b

def d (a b : ℕ) (r : Col a b) : ℕ := a.choose r*b.choose r

def p (a b : ℕ) (i : Points a b) : ℕ := a.choose i.1*b.choose i.2

def f (a b : ℕ) (i : Points a b) (r : Col a b) : ℤ :=
  Medium.kZ a i.1 r*Medium.kZ b i.2 r

theorem f_cast (a b : ℕ) (i : Points a b) (r : Col a b) :
    (f a b i r:ℝ)=K a i.1 r*K b i.2 r := by
  simp only [f,Int.cast_mul,Medium.kZ_cast]

theorem box_sum (a b : ℕ) (g : Index → ℝ) :
    (∑ i : Points a b, g (i.1,i.2))=∑ i∈box a b,g i := by
  rw [Fintype.sum_prod_type,box,sum_product]
  have hj (i : Fin (a+1)) : (∑ j : Fin (b+1),g (i,j))=∑ j∈range (b+1),g (i,j) :=
    Fin.sum_univ_eq_sum_range (fun j : ℕ => g (i.val,j)) (b+1)
  simp_rw [hj]
  exact Fin.sum_univ_eq_sum_range (fun i : ℕ => ∑ j∈range (b+1),g (i,j)) (a+1)

theorem orth (a b : ℕ) (r t : Col a b) :
    (∑ i : Points a b, (p a b i:ℝ)*(f a b i r:ℝ)*(f a b i t:ℝ))=
      if r=t then (2:ℝ)^(a+b)*d a b r else 0 := by
  simp only [p,Nat.cast_mul,f_cast,Fintype.sum_prod_type]
  have he (i : Fin (a+1)) (j : Fin (b+1)) :
    (a.choose i:ℝ)*b.choose j*(K a i r*K b j r)*(K a i t*K b j t)=
      ((a.choose i:ℝ)*K a i r*K a i t)*((b.choose j:ℝ)*K b j r*K b j t) := by ring
  simp_rw [he,←mul_sum,←sum_mul]
  rw [Fin.sum_univ_eq_sum_range (fun i => (a.choose i:ℝ)*K a i r*K a i t),
    Fin.sum_univ_eq_sum_range (fun i => (b.choose i:ℝ)*K b i r*K b i t),K_orth,K_orth]
  by_cases h : r=t
  · subst t
    simp [d,pow_add,Nat.cast_mul]
    ring
  · have hn : (t:ℕ)≠r := fun e => h (Fin.ext e).symm
    simp [h,hn]

theorem frame (a b : ℕ) (x : Col a b → ℝ) :
    energy (fun i => (p a b i:ℝ)) (fun _ => 1) (fun i r => (f a b i r:ℝ)) x=
      (2:ℝ)^(a+b)*dot (fun r => (d a b r:ℝ)) x x :=
  frame_of_orth _ _ _ _ (orth a b) x

theorem contra (a b : ℕ) (s : ℝ) (c : Index → ℝ)
    (ht : ∀ x : Col a b → ℝ,
      energy (fun i => (p a b i:ℝ)) (fun i => c (i.1,i.2))
        (fun i r => (f a b i r:ℝ)) x≤s*2^(a+b)*dot (fun r => (d a b r:ℝ)) x x) :
    Medium.Contra a b s c := by
  intro u
  let v (r : ℕ) := u r/Medium.D a b r
  have he := ht (fun r => v r)
  have hl (i : Index) :
      c i*applyZ a b u i^2=
        c i*Medium.B a b i^2*(∑ r : Col a b, Medium.P a b i r*v r)^2 := by
    rw [(Medium.formulas a b u).1,mul_pow,←mul_assoc,cols,
      Fin.sum_univ_eq_sum_range (fun r => Medium.P a b i r*v r)]
  have el : energy (fun i => (p a b i:ℝ)) (fun i => c (i.1,i.2))
      (fun i r => (f a b i r:ℝ)) (fun r => v r)=
      ∑ i∈box a b,c i*applyZ a b u i^2 := by
    simp only [energy,eval,f_cast,p,Nat.cast_mul]
    rw [←box_sum]
    apply sum_congr rfl
    intro i _
    rw [hl,Medium.B_sq]
    simp only [Medium.P]
    ring
  rw [el] at he
  refine he.trans_eq ?_
  rw [(Medium.formulas a b u).2,cols,mul_sum]
  rw [←Fin.sum_univ_eq_sum_range (fun r => s*(Medium.D a b r^2*(u r/Medium.D a b r)^2))]
  simp only [dot,mul_sum,Medium.D_sq,d,Nat.cast_mul]
  change (∑ r : Col a b, _) = ∑ r : Col a b, _
  apply sum_congr rfl
  intros; ring

def first (a b : ℕ) : Points a b := (⟨0,by omega⟩,⟨0,by omega⟩)
def last (a b : ℕ) : Points a b := (⟨a,by omega⟩,⟨b,by omega⟩)

theorem p_first (a b : ℕ) : p a b (first a b)=1 := by simp [p,first]
theorem p_last (a b : ℕ) : p a b (last a b)=1 := by simp [p,last]

theorem f_first (a b : ℕ) (r : Col a b) : (f a b (first a b) r:ℝ)=d a b r := by
  rw [f_cast]
  simp [first,K_first,d,Nat.cast_mul]

theorem f_last (a b : ℕ) (r : Col a b) : (f a b (last a b) r:ℝ)=d a b r := by
  rw [f_cast]
  simp only [last,K_last,d,Nat.cast_mul]
  have h : ((-1:ℝ)^r.val)^2=1 := by
    rw [←pow_mul,Nat.mul_comm r.val 2,pow_mul]; norm_num
  calc
    _ = ((-1:ℝ)^r.val)^2*((a.choose r:ℝ)*b.choose r) := by ring
    _ = _ := by rw [h,one_mul]

theorem endpoints (a b : ℕ) (c full : Points a b → ℝ) (ce : ℝ)
    (hc : ∀ i, full i=c i+(if i=first a b then ce else 0)+(if i=last a b then ce else 0))
    (x : Col a b → ℝ) :
    energy (fun i => (p a b i:ℝ)) full (fun i r => (f a b i r:ℝ)) x=
      energy (fun i => (p a b i:ℝ)) c (fun i r => (f a b i r:ℝ)) x+
        (2*ce)*(dot (fun r => (d a b r:ℝ)) (fun _ => 1) x)^2 := by
  have e0 : eval (fun i r => (f a b i r:ℝ)) x (first a b)=
      dot (fun r => (d a b r:ℝ)) (fun _ => 1) x := by simp [eval,dot,f_first]
  have e1 : eval (fun i r => (f a b i r:ℝ)) x (last a b)=
      dot (fun r => (d a b r:ℝ)) (fun _ => 1) x := by simp [eval,dot,f_last]
  simp only [energy,hc,mul_add,add_mul,sum_add_distrib,mul_ite,ite_mul,
    mul_zero,zero_mul,sum_ite_eq',mem_univ,if_true,p_first,p_last,Nat.cast_one,one_mul,e0,e1]
  ring

#print axioms frame
#print axioms contra
end Strichartz.Med.Resolvent32
