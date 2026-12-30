module

public import Strichartz.ZonalRotation
import all Strichartz.ZonalRotation

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Gram kernel estimates for finite complex measures on the input
and output spaces. -/
noncomputable section
open Finset Real
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Gauss.Zonal
open Tensor

variable {A B : Type}
def bracket (S : Finset A) (a : A → ℂ) (T : Finset B) (b : B → ℂ) :
    (A → B → ℝ) →ₗ[ℝ] ℝ where
  toFun K := ∑ x ∈ S, ∑ y ∈ T, (conj (a x)*b y).re * K x y
  map_add' _ _ := by simp [mul_add,sum_add_distrib]
  map_smul' _ _ := by simp [mul_sum,mul_left_comm]

def Gram (K : A → A → ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (F : A → ι → ℝ), ∀ x y, K x y = ∑ i, F x i * F y i

theorem Gram.pull {K : A → A → ℝ} (h : Gram K) (u : B → A) (w : B → ℝ)
    {c : ℝ} (hc : 0 ≤ c) :
    Gram (fun x y => c * (w x * w y * K (u x) (u y))) := by
  obtain ⟨ι,hi,F,hf⟩ := h
  refine ⟨ι,hi,fun x i => √c*w x*F (u x) i,fun x y => ?_⟩
  dsimp only
  rw [hf,mul_sum,mul_sum]
  exact sum_congr rfl fun i _ => by
    linear_combination -w x*w y*F (u x) i*F (u y) i * sq_sqrt hc

theorem Gram.prod {K : A → A → ℝ} {L : B → B → ℝ}
    (h : Gram K) (h' : Gram L) {E : Type} (u : E → A) (v : E → B) :
    Gram (fun x y => K (u x) (u y) * L (v x) (v y)) := by
  obtain ⟨ι,hi,F,hf⟩ := h
  obtain ⟨κ,hk,G,hg⟩ := h'
  refine ⟨ι × κ,inferInstance,fun x i => F (u x) i.1*G (v x) i.2,fun x y => ?_⟩
  dsimp only
  rw [hf,hg,sum_mul_sum,Fintype.sum_prod_type]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem gramH (l : ℕ) : Gram (harmonic l) := by
  obtain ⟨ι,hi,F,h⟩ := harmonic_gram l
  have hg : 0 ≤ g l := by unfold g; positivity
  refine ⟨ι,hi,fun x i => √(g l)*F i x,fun x y => ?_⟩
  rw [h,mul_sum]
  exact sum_congr rfl fun i _ => by
    linear_combination -F i x*F i y * sq_sqrt hg

theorem gramZ (n l : ℕ) : Gram (Z n l) := by
  have h := (gramH l).pull id (fun x => R x^n) (beta_pos n l).le
  convert h using 1
  ext x y
  rw [Z_apply]
  simp only [id_eq]
  ring

theorem gramP (d : ℕ) : Gram (P d) := by
  obtain ⟨ι,hi,F,_,h⟩ := feature id d
  have ha : Gram (fun x y : R3 => ⟪x,y⟫_ℝ^d) := ⟨ι,hi,F,fun x y => (h x y).1.symm⟩
  have hg : 0 ≤ g d := by unfold g; positivity
  convert ha.pull id (fun _ => 1) hg using 1
  ext x y
  simp only [P,Pi.smul_apply,smul_eq_mul,real_inner_comm y x,id_eq,one_mul]

def vec {ι : Type} [Fintype ι] (S : Finset A) (a : A → ℂ) (F : A → ι → ℝ) :=
  ∑ x ∈ S, a x • Fourth.emb (F x)

theorem gram_bracket {ι : Type} [Fintype ι] (S : Finset A) (a : A → ℂ)
    (T : Finset B) (b : B → ℂ) (F : A → ι → ℝ) (G : B → ι → ℝ) :
    bracket S a T b (fun x y => ∑ i, F x i * G y i) =
      (⟪vec S a F,vec T b G⟫_ℂ).re := by
  unfold vec
  rw [sum_inner]
  simp only [inner_sum,inner_smul_left,inner_smul_right,Fourth.eip,Complex.re_sum,bracket,
    LinearMap.coe_mk,AddHom.coe_mk,Fourth.ip]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem Gram.nn {K : A → A → ℝ} (h : Gram K) (S : Finset A) (a : A → ℂ) :
    0 ≤ bracket S a S a K := by
  obtain ⟨ι,hi,F,hf⟩ := h
  rw [show K = _ from funext fun x => funext fun y => hf x y,gram_bracket,← RCLike.re_to_complex,
    ← @InnerProductSpace.norm_sq_eq_re_inner ℂ]
  exact sq_nonneg _

theorem Gram.bound {E : Type} {K : E → E → ℝ} (h : Gram K)
    (S : Finset A) (a : A → ℂ) (T : Finset B) (b : B → ℂ)
    (u : A → E) (v : B → E) (f : A → ℝ) (g : B → ℝ) :
    (bracket S a T b (fun x y => f x*g y*K (u x) (v y)))^2 ≤
    bracket S a S a (fun x y => f x*f y*K (u x) (u y)) *
    bracket T b T b (fun x y => g x*g y*K (v x) (v y)) := by
  obtain ⟨ι,hi,F,hf⟩ := h
  have he {X Y : Type} (U : X → E) (V : Y → E) (p : X → ℝ) (q : Y → ℝ) :
      (fun x y => p x*q y*K (U x) (V y)) =
      (fun x y => ∑ i, (p x*F (U x) i)*(q y*F (V y) i)) := by
    ext x y
    rw [hf,mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [he u v,he u u,he v v,gram_bracket,gram_bracket,gram_bracket]
  generalize vec S a (fun r i => f r * F (u r) i) = x
  generalize vec T b (fun r i => g r * F (v r) i) = y
  have hxy := (Complex.abs_re_le_norm ⟪x,y⟫_ℂ).trans (norm_inner_le_norm x y)
  have hx : (⟪x,x⟫_ℂ).re = ‖x‖^2 := (@InnerProductSpace.norm_sq_eq_re_inner ℂ _ _ _ _ x).symm
  have hy : (⟪y,y⟫_ℂ).re = ‖y‖^2 := (@InnerProductSpace.norm_sq_eq_re_inner ℂ _ _ _ _ y).symm
  rw [hx,hy,← mul_pow,← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) hxy 2

end Strichartz.Free.Gauss.Zonal
