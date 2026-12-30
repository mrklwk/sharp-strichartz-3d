module

public import Strichartz.ResolventKraw32
import all Strichartz.ResolventKraw32
public import Strichartz.Finite30DegreeCentral
import all Strichartz.Finite30DegreeCentral

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Rational scalar and vector checks for the actual middle-degree blocks. -/
namespace Strichartz.Med.Resolvent32
open Finset Free.Stability.Hermite Finite30
open Strichartz.Resolvent32
set_option maxHeartbeats 1200000

theorem certified (a b M q ce : ℕ)
    (full : ℕ → ℕ → ℕ) (c : Points a b → ℕ)
    (v t r : Col a b → ℚ) (y : Points a b → ℚ) (ρ : ℚ)
    (hc : ∀ i, c i≤q) (hq : q<M)
    (hsplit : ∀ i : Points a b, full i.1 i.2=c i+
      (if i=first a b then ce else 0)+(if i=last a b then ce else 0))
    (hforward : ∀ i, (∑ j : Col a b, (f a b i j:ℚ)*v j)=y i)
    (hback : ∀ j, (∑ i : Points a b, (p a b i:ℚ)*c i*(f a b i j:ℚ)*y i)=t j)
    (hres : ∀ j, (M:ℚ)*2^(a+b)*d a b j*v j-t j=(d a b j:ℚ)*(1-r j))
    (hr : (∑ j : Col a b, (d a b j:ℚ)*r j*r j)≤((M:ℚ)-q)*2^(a+b)*ρ)
    (hcert : (2*ce:ℚ)*((∑ j : Col a b, (d a b j:ℚ)*v j)+
      (∑ j : Col a b, (d a b j:ℚ)*r j*v j)+ρ)≤1) :
    Medium.Contra a b M (fun i => full i.1 i.2) := by
  have hf (i : Points a b) : eval (fun i j => (f a b i j:ℝ)) (fun j => (v j:ℝ)) i=(y i:ℝ) := by
    have h := congrArg (fun z : ℚ => (z:ℝ)) (hforward i)
    simpa only [eval,Rat.cast_sum,Rat.cast_mul,Rat.cast_intCast] using h
  have hb (j : Col a b) : (∑ i : Points a b,
      (p a b i:ℝ)*(c i:ℝ)*(f a b i j:ℝ)*(y i:ℝ))=(t j:ℝ) := by
    exact_mod_cast hback j
  have hg : 0<((M:ℝ)-q)*(2:ℝ)^(a+b) :=
    mul_pos (sub_pos.mpr (by exact_mod_cast hq)) (by positivity)
  have he (j : Col a b) :
      (M:ℝ)*2^(a+b)*(d a b j:ℝ)*(v j:ℝ)-
        (∑ i : Points a b, (p a b i:ℝ)*(c i:ℝ)*(f a b i j:ℝ)*
          eval (fun i j => (f a b i j:ℝ)) (fun j => (v j:ℝ)) i)=
      (d a b j:ℝ)*(1-(r j:ℝ)) := by
    simp only [hf,hb]
    exact_mod_cast hres j
  have hrr : Strichartz.Resolvent32.dot (fun j => (d a b j:ℝ)) (fun j => (r j:ℝ)) (fun j => (r j:ℝ))≤
      (((M:ℝ)-q)*(2:ℝ)^(a+b))*(ρ:ℝ) := by
    unfold Strichartz.Resolvent32.dot
    have h := (Rat.cast_le (K:=ℝ)).mpr hr
    simpa only [Rat.cast_sum,Rat.cast_mul,Rat.cast_sub,Rat.cast_natCast,
      Rat.cast_pow,Rat.cast_ofNat] using h
  have hcc : (2*(ce:ℝ))*(Strichartz.Resolvent32.dot (fun j => (d a b j:ℝ)) (fun _ => 1) (fun j => (v j:ℝ))+
      Strichartz.Resolvent32.dot (fun j => (d a b j:ℝ)) (fun j => (r j:ℝ)) (fun j => (v j:ℝ))+(ρ:ℝ))≤1 := by
    simp only [Strichartz.Resolvent32.dot,mul_one]
    exact_mod_cast hcert
  have h := frame_vector (fun j => (d a b j:ℝ)) (fun i => (p a b i:ℝ))
    (fun i => (c i:ℝ)) (fun i j => (f a b i j:ℝ))
    (fun _ => 1) (fun j => (v j:ℝ)) (fun j => (r j:ℝ))
    (fun _ => Nat.cast_nonneg _) (fun _ => Nat.cast_nonneg _)
    (frame a b) (fun i => Nat.cast_le.mpr (hc i)) hg (by positivity : 0≤2*(ce:ℝ)) he hrr hcc
  apply contra a b M (fun i => full i.1 i.2)
  intro x
  have hs (i : Points a b) : (full i.1 i.2:ℝ)=(c i:ℝ)+
      (if i=first a b then (ce:ℝ) else 0)+(if i=last a b then (ce:ℝ) else 0) := by
    exact_mod_cast hsplit i
  rw [endpoints a b _ _ (ce:ℝ) hs]
  exact h x

theorem rect_of_contra (r : Row) (hr : r.check=true) (a b : ℕ)
    (ht : tests a b (fastCost r a b)=true)
    (hc : Medium.Contra a b mass (fun i => delta (fastCost r a b i.1 i.2))) : r.Rect a b := by
  rw [fastCost_eq,←cost_eq r hr] at ht hc
  intro f hf
  exact Medium.complex_bound a b (by norm_num [mass]) (fun _ => Nat.cast_nonneg _)
    hc _ _ (covered r a b hr ht f hf)

theorem divided_dot {ι : Type*} [Fintype ι] (a v : ι → ℤ) (D : ℕ) :
    (∑ j, (a j:ℚ)*((v j:ℚ)/D))=((∑ j,a j*v j:ℤ):ℚ)/D := by
  simp only [←mul_div_assoc,←sum_div,Int.cast_sum,Int.cast_mul]

#print axioms certified
#print axioms rect_of_contra
end Strichartz.Med.Resolvent32
