module

public import Mathlib.Data.Real.Basic
import all Mathlib.Data.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import all Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic
import all Mathlib.Tactic

@[expose] public section


/-! A finite rank-one certificate, proved by completing a square.
The candidate vector is arbitrary; its residual is checked explicitly. -/
noncomputable section
namespace Strichartz.Resolvent32
open Finset
variable {ι : Type*} [Fintype ι]

def dot (w x y : ι → ℝ) : ℝ := ∑ i, w i*x i*y i

def form (A : ι → ι → ℝ) (x y : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, A i j*x i*y j

theorem form_symm (A : ι → ι → ℝ) (hA : ∀ i j, A i j=A j i)
    (x y : ι → ℝ) : form A x y=form A y x := by
  unfold form
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [hA]
  ring

theorem form_shift (A : ι → ι → ℝ) (hA : ∀ i j, A i j=A j i)
    (x v : ι → ℝ) (t : ℝ) :
    form A (fun i => x i-t*v i) (fun i => x i-t*v i) =
      form A x x-2*t*form A x v+t^2*form A v v := by
  calc
    _ = form A x x-t*form A v x-t*form A x v+t^2*form A v v := by
      unfold form
      simp only [mul_sum,←sum_sub_distrib,←sum_add_distrib]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intros; ring
    _ = _ := by rw [form_symm A hA v x]; ring

theorem form_vector (A : ι → ι → ℝ) (w u v r : ι → ℝ)
    (h : ∀ i, (∑ j, A i j*v j)=w i*(u i-r i)) (x : ι → ℝ) :
    form A x v=dot w u x-dot w r x := by
  unfold form dot
  rw [←sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  calc
    (∑ j, A i j*x i*v j) = x i*∑ j, A i j*v j := by
      rw [mul_sum]; apply sum_congr rfl; intros; ring
    _ = _ := by rw [h]; ring

theorem weighted_young (w r z : ι → ℝ) (hw : ∀ i, 0≤w i)
    {γ ρ t : ℝ} (hγ : 0<γ) (hr : dot w r r≤γ*ρ) :
    2*t*dot w r z≤γ*dot w z z+ρ*t^2 := by
  have hsq : 0≤∑ i, w i*(γ*z i-t*r i)^2 :=
    sum_nonneg (fun i _ => mul_nonneg (hw i) (sq_nonneg _))
  have he : (∑ i, w i*(γ*z i-t*r i)^2) =
      γ^2*dot w z z-2*γ*t*dot w r z+t^2*dot w r r := by
    unfold dot
    simp only [mul_sum,←sum_sub_distrib,←sum_add_distrib]
    apply sum_congr rfl
    intros; ring
  rw [he] at hsq
  have hb := mul_le_mul_of_nonneg_left hr (sq_nonneg t)
  apply (mul_le_mul_iff_left₀ hγ).mp
  nlinarith only [hsq,hb]

theorem rank_one (A : ι → ι → ℝ) (w u v r : ι → ℝ)
    (hw : ∀ i, 0≤w i) (hA : ∀ i j, A i j=A j i)
    {γ ρ τ : ℝ} (hγ : 0<γ) (hτ : 0≤τ)
    (hgap : ∀ x, γ*dot w x x≤form A x x)
    (hAv : ∀ i, (∑ j, A i j*v j)=w i*(u i-r i))
    (hr : dot w r r≤γ*ρ)
    (hc : τ*(2*dot w u v-form A v v+ρ)≤1) :
    ∀ x, τ*(dot w u x)^2≤form A x x := by
  intro x
  let t := τ*dot w u x
  let z := fun i => x i-t*v i
  have hg := hgap z
  have hy := weighted_young w r z hw hγ (t:=t) hr
  have hs := form_shift A hA x v t
  have hv := form_vector A w u v r hAv x
  have hvv := form_vector A w u v r hAv v
  have hz : dot w r z=dot w r x-t*dot w r v := by
    simp only [dot,z,mul_sub,←mul_assoc,Finset.sum_sub_distrib]
    congr 1
    rw [mul_sum]
    apply sum_congr rfl
    intros; ring
  change γ*dot w z z≤form A (fun i => x i-t*v i) (fun i => x i-t*v i) at hg
  rw [hs] at hg
  rw [hz] at hy
  have hm := mul_le_mul_of_nonneg_right hc
    (mul_nonneg hτ (sq_nonneg (dot w u x)))
  dsimp only [t] at hg hy
  rw [hv,hvv] at hg
  rw [hvv] at hm
  nlinarith only [hg,hy,hm]

#print axioms rank_one
end Strichartz.Resolvent32
