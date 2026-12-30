module

public import Strichartz.ResolventProducts33
import all Strichartz.ResolventProducts33
public import Strichartz.ResolventFiniteRank33
import all Strichartz.ResolventFiniteRank33

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Arbitrary exceptional rows in the actual Krawtchouk frame. -/
namespace Strichartz.Med.Resolvent33
open Finset Free.Stability.Hermite
open Strichartz.Resolvent32 Strichartz.Resolvent33
open Strichartz.Med.Resolvent32
variable {E : Type} [Fintype E] [DecidableEq E]

theorem exceptional_energy (a b : ℕ) (base full : Points a b → ℝ)
    (site : E → Points a b) (extra : E → ℝ) (U : E → Col a b → ℝ)
    (hs : ∀ i,full i=base i+∑ k,if i=site k then extra k else 0)
    (hu : ∀ k r,(d a b r:ℝ)*U k r=(f a b (site k) r:ℝ))
    (x : Col a b → ℝ) :
    energy (fun i => (p a b i:ℝ)) full (fun i r => (f a b i r:ℝ)) x=
      energy (fun i => (p a b i:ℝ)) base (fun i r => (f a b i r:ℝ)) x+
      ∑ k,(p a b (site k):ℝ)*extra k*(Strichartz.Resolvent32.dot (fun r => (d a b r:ℝ)) (U k) x)^2 := by
  have he (k : E) : eval (fun i r => (f a b i r:ℝ)) x (site k)=
      Strichartz.Resolvent32.dot (fun r => (d a b r:ℝ)) (U k) x := by
    simp only [eval,Strichartz.Resolvent32.dot,hu]
  simp only [energy,hs,mul_add,add_mul,sum_add_distrib,mul_sum,sum_mul]
  congr 1
  rw [sum_comm]
  simp only [mul_ite,ite_mul,mul_zero,zero_mul,sum_ite_eq',mem_univ,if_true,he]

def qdot {J : Type*} [Fintype J] (w x y : J → ℚ) : ℚ := ∑ j,w j*x j*y j

def qreduced {J : Type*} [Fintype J] (γ : ℚ) (w : J → ℚ) (c : E → ℚ)
    (U V R : E → J → ℚ) (k l : E) : ℚ :=
  (if k=l then c k else 0)-c k*c l*qdot w (U k) (V l)-
    c k*c l*qdot w (R k) (V l)-c k*c l*qdot w (R k) (R l)/γ

theorem qreduced_cast {J : Type*} [Fintype J] (γ : ℚ) (w : J → ℚ) (c : E → ℚ)
    (U V R : E → J → ℚ) (k l : E) :
    (qreduced γ w c U V R k l:ℝ)=
      reduced (γ:ℝ) (fun j => (w j:ℝ)) (fun k => (c k:ℝ))
        (fun k j => (U k j:ℝ)) (fun k j => (V k j:ℝ)) (fun k j => (R k j:ℝ)) k l := by
  simp only [qreduced,reduced,cross,qdot,Strichartz.Resolvent32.dot,
    Rat.cast_sub,Rat.cast_mul,Rat.cast_div,Rat.cast_sum,apply_ite,Rat.cast_zero]

theorem positive_form (G : E → E → ℚ) (hg : Free.Gauss.RatTest.Positive G) (z : E → ℝ) :
    0≤Strichartz.Resolvent32.form (fun k l => (G k l:ℝ)) z z := by
  have h := hg.nn (fun k => (z k:ℂ))
  simp only [Free.Gauss.RatTest.energy,Complex.conj_ofReal,←Complex.ofReal_mul,Complex.ofReal_re] at h
  convert h using 1
  unfold Strichartz.Resolvent32.form
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intros; ring

theorem form_average (T : E → E → ℝ) (z : E → ℝ) :
    Strichartz.Resolvent32.form (fun k l => (T k l+T l k)/2) z z=Strichartz.Resolvent32.form T z z := by
  have ht : Strichartz.Resolvent32.form (fun k l => T l k) z z=Strichartz.Resolvent32.form T z z := by
    unfold Strichartz.Resolvent32.form
    rw [sum_comm]
    apply sum_congr rfl
    intro k _
    apply sum_congr rfl
    intros; ring
  calc
    _ = (Strichartz.Resolvent32.form T z z+Strichartz.Resolvent32.form (fun k l => T l k) z z)/2 := by
      simp only [Strichartz.Resolvent32.form,add_div,add_mul,sum_add_distrib,div_mul_eq_mul_div,←sum_div]
    _ = _ := by rw [ht]; ring

theorem arbitrary_certificate (a b M q : ℕ)
    (full : ℕ → ℕ → ℕ) (base : Points a b → ℕ)
    (site : E → Points a b) (extra : E → ℕ)
    (U V R T : E → Col a b → ℚ) (Y : E → Points a b → ℚ) (G : E → E → ℚ)
    (hb : ∀ i,base i≤q) (hq : q<M)
    (hsplit : ∀ i : Points a b,full i.1 i.2=base i+∑ k,if i=site k then extra k else 0)
    (hU : ∀ k j,(d a b j:ℚ)*U k j=(f a b (site k) j:ℚ))
    (hforward : ∀ k i,(∑ j : Col a b,(f a b i j:ℚ)*V k j)=Y k i)
    (hback : ∀ k j,(∑ i : Points a b,(p a b i:ℚ)*base i*(f a b i j:ℚ)*Y k i)=T k j)
    (hres : ∀ k j,(M:ℚ)*2^(a+b)*d a b j*V k j-T k j=(d a b j:ℚ)*(U k j-R k j))
    (hG : ∀ k l,G k l=(qreduced (((M:ℚ)-q)*2^(a+b)) (fun j => (d a b j:ℚ))
        (fun k => (p a b (site k):ℚ)*extra k) U V R k l+
      qreduced (((M:ℚ)-q)*2^(a+b)) (fun j => (d a b j:ℚ))
        (fun k => (p a b (site k):ℚ)*extra k) U V R l k)/2)
    (hpos : Free.Gauss.RatTest.Positive G) :
    Medium.Contra a b M (fun i => full i.1 i.2) := by
  have hf (k : E) (i : Points a b) :
      eval (fun i j => (f a b i j:ℝ)) (fun j => (V k j:ℝ)) i=(Y k i:ℝ) := by
    have h := congrArg (fun z : ℚ => (z:ℝ)) (hforward k i)
    simpa only [eval,Rat.cast_sum,Rat.cast_mul,Rat.cast_intCast] using h
  have ht (k : E) (j : Col a b) :
      (∑ i : Points a b,(p a b i:ℝ)*(base i:ℝ)*(f a b i j:ℝ)*(Y k i:ℝ))=(T k j:ℝ) := by
    exact_mod_cast hback k j
  have ha (k : E) (j : Col a b) :
      (M:ℝ)*2^(a+b)*(d a b j:ℝ)*(V k j:ℝ)-
        (∑ i : Points a b,(p a b i:ℝ)*(base i:ℝ)*(f a b i j:ℝ)*
          eval (fun i j => (f a b i j:ℝ)) (fun j => (V k j:ℝ)) i)=
        (d a b j:ℝ)*((U k j:ℝ)-(R k j:ℝ)) := by
    simp only [hf,ht]
    exact_mod_cast hres k j
  have hg : 0<((M:ℝ)-q)*2^(a+b) :=
    mul_pos (sub_pos.mpr (by exact_mod_cast hq)) (by positivity)
  have he : (fun k l => (G k l:ℝ))=fun k l =>
      (reduced (((M:ℝ)-q)*2^(a+b)) (fun j => (d a b j:ℝ))
          (fun k => (p a b (site k):ℝ)*extra k)
          (fun k j => (U k j:ℝ)) (fun k j => (V k j:ℝ)) (fun k j => (R k j:ℝ)) k l+
       reduced (((M:ℝ)-q)*2^(a+b)) (fun j => (d a b j:ℝ))
          (fun k => (p a b (site k):ℝ)*extra k)
          (fun k j => (U k j:ℝ)) (fun k j => (V k j:ℝ)) (fun k j => (R k j:ℝ)) l k)/2 := by
    funext k l
    rw [hG]
    simp only [Rat.cast_div,Rat.cast_add,Rat.cast_ofNat,qreduced_cast,
      Rat.cast_mul,Rat.cast_sub,Rat.cast_pow,Rat.cast_natCast]
  have hsmall (z : E → ℝ) : 0≤Strichartz.Resolvent32.form
      (reduced (((M:ℝ)-q)*2^(a+b)) (fun j => (d a b j:ℝ))
        (fun k => (p a b (site k):ℝ)*extra k)
        (fun k j => (U k j:ℝ)) (fun k j => (V k j:ℝ)) (fun k j => (R k j:ℝ))) z z := by
    have h := positive_form G hpos z
    rw [he,form_average] at h
    exact h
  have h := frame_finite_rank (fun j => (d a b j:ℝ)) (fun i => (p a b i:ℝ))
    (fun i => (base i:ℝ)) (fun i j => (f a b i j:ℝ))
    (fun k => (p a b (site k):ℝ)*extra k)
    (fun k j => (U k j:ℝ)) (fun k j => (V k j:ℝ)) (fun k j => (R k j:ℝ))
    (fun _ => Nat.cast_nonneg _) (fun _ => Nat.cast_nonneg _) (frame a b)
    (fun i => Nat.cast_le.mpr (hb i)) hg ha hsmall
  apply contra a b M (fun i => full i.1 i.2)
  intro x
  have hs (i : Points a b) : (full i.1 i.2:ℝ)=(base i:ℝ)+
      ∑ k,if i=site k then (extra k:ℝ) else 0 := by exact_mod_cast hsplit i
  have hu (k : E) (j : Col a b) : (d a b j:ℝ)*(U k j:ℝ)=(f a b (site k) j:ℝ) := by
    exact_mod_cast hU k j
  rw [exceptional_energy a b _ _ site _ _ hs hu]
  exact h x

#print axioms exceptional_energy
#print axioms arbitrary_certificate
end Strichartz.Med.Resolvent33
