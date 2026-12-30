module

public import Strichartz.SixPolyMon
import all Strichartz.SixPolyMon

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Totality of complex Gaussian monomials on the plane

Orthogonality to all monomials annihilates every power of every linear
phase. The Gaussian gives an integrable majorant for its Taylor series.
Fourier uniqueness then gives the assertion for arbitrary L² inputs. -/
noncomputable section
open MeasureTheory Real Filter Finset Submodule
open scoped InnerProductSpace ComplexConjugate Topology
namespace Strichartz.Free.Stability.Six

private def phaseLin (y x : Plane₂) := (↑⟪x,y⟫_ℝ:ℂ)*Complex.I

private theorem phase_split (y x : Plane₂) : phaseLin y x =
    (conj (zeta y)*Complex.I/2)*zeta x + (zeta y*Complex.I/2)*conj (zeta x) := by
  have he : ⟪x,y⟫_ℝ = y.ofLp.1*x.ofLp.1 + y.ofLp.2*x.ofLp.2 := by
    rw [WithLp.prod_inner_apply]
    rfl
  rw [phaseLin,he]
  simp only [zeta,map_add,map_mul,Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_add,
    Complex.ofReal_mul]
  ring_nf
  simp only [Complex.I_pow_three]
  ring

private def Vanishes (f : Plane₂ → ℂ) := Integrable f V ∧ (∫ x, f x ∂V) = 0

private theorem Vanishes.combine {f g : Plane₂ → ℂ} (hf : Vanishes f) (hg : Vanishes g)
    (c d : ℂ) : Vanishes (fun x => c*f x + d*g x) := by
  refine ⟨(hf.1.const_mul c).add (hg.1.const_mul d),?_⟩
  erw [integral_add (hf.1.const_mul _) (hg.1.const_mul _),integral_const_mul c f,integral_const_mul d g,
    hf.2,hg.2,mul_zero,mul_zero,add_zero]

private theorem vanish_powers {u : Plane₂ → ℂ}
    (hu : ∀ a d : ℕ, Vanishes (fun x => u x * (zeta x ^ a * conj (zeta x) ^ d)))
    (y : Plane₂) (n : ℕ) (a d : ℕ) :
    Vanishes (fun x => u x * (zeta x ^ a * conj (zeta x) ^ d) * phaseLin y x ^ n) := by
  induction n generalizing a d with
  | zero => simpa only [pow_zero,mul_one] using hu a d
  | succ n ih =>
    have hh := (ih (a+1) d).combine (ih a (d+1)) (conj (zeta y)*Complex.I/2)
      (zeta y*Complex.I/2)
    convert hh using 1
    ext x
    rw [pow_succ,phase_split]
    ring

private def partialExp (z : ℂ) (n : ℕ) := ∑ i ∈ range n, z^i / (i.factorial:ℂ)

private theorem partial_limit (z : ℂ) :
    Tendsto (partialExp z) atTop (𝓝 (Complex.exp z)) := by
  rw [Complex.exp_eq_exp_ℂ]
  exact (NormedSpace.expSeries_div_hasSum_exp z).tendsto_sum_nat

private theorem partial_bound (y x : Plane₂) (n : ℕ) :
    ‖partialExp (phaseLin y x) n‖ ≤ Real.exp (‖y‖ * ‖x‖) := by
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_div,norm_pow,Complex.norm_natCast]
  refine (Real.sum_le_exp_of_nonneg (norm_nonneg _) n).trans (Real.exp_le_exp.mpr ?_)
  rw [phaseLin,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,mul_comm]
  exact norm_inner_le_norm x y

private theorem vanish_partial {u : Plane₂ → ℂ}
    (hu : ∀ a d : ℕ, Vanishes (fun x => u x * (zeta x ^ a * conj (zeta x) ^ d)))
    (y : Plane₂) (n : ℕ) : Vanishes (fun x => u x * partialExp (phaseLin y x) n) := by
  have h (i : ℕ) : Vanishes (fun x => u x * phaseLin y x ^ i) := by
    simpa only [pow_zero,mul_one] using vanish_powers hu y i 0 0
  simp only [partialExp,mul_sum,← mul_div_assoc]
  refine ⟨integrable_finsetSum (range n) (fun i _ => (h i).1.div_const (i.factorial:ℂ)),?_⟩
  erw [integral_finsetSum (range n) (fun i _ => (h i).1.div_const (i.factorial:ℂ))]
  exact sum_eq_zero fun i _ => by erw [integral_div,(h i).2,zero_div]

private theorem vanish_character (b : Phase) (h : PlaneH) (u : Plane₂ → ℂ)
    (he : ∀ x, u x = conj (h x) * probe b x)
    (hu : ∀ a d : ℕ, Vanishes (fun x => u x * (zeta x ^ a * conj (zeta x) ^ d)))
    (y : Plane₂) : (∫ x, u x * collisionChar y x ∂V) = 0 := by
  let B := fun x : Plane₂ => ‖h x‖ * Real.exp (‖y‖*‖x‖-‖x‖^2)
  have hb : Integrable B V := (Lp.memLp h).norm.integrable_mul (gaussian_exp_mem ‖y‖)
  have hlim : Tendsto (fun n : ℕ => ∫ x, u x * partialExp (phaseLin y x) n ∂V) atTop
      (𝓝 (∫ x, u x * collisionChar y x ∂V)) := by
    refine tendsto_integral_of_dominated_convergence B (fun n => (vanish_partial hu y n).1.1)
      hb ?_ ?_
    · intro n
      filter_upwards [probe_norm b] with x hx
      rw [norm_mul,he,norm_mul,Complex.norm_conj,hx]
      refine (mul_le_mul_of_nonneg_left (partial_bound y x n) (by positivity)).trans_eq ?_
      rw [mul_assoc,← Real.exp_add,add_comm]
      exact congrArg (fun r => ‖h x‖ * Real.exp r) (sub_eq_add_neg _ _).symm
    · exact .of_forall fun x => (partial_limit _).const_mul _
  have hz : (fun n : ℕ => ∫ x, u x * partialExp (phaseLin y x) n ∂V) = fun _ => 0 :=
    funext fun n => (vanish_partial hu y n).2
  rw [hz] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

theorem mon_total (b : Phase) (g : PlaneH) :
    g ∈ hull (Set.range (fun i : ℕ × ℕ => mon b i.1 i.2)) := by
  unfold hull
  rw [← orthogonal_orthogonal_eq_closure,mem_orthogonal]
  intro h hh
  let u : Plane₂ → ℂ := fun x => conj (h x) * probe b x
  have hu : ∀ a d : ℕ, Vanishes (fun x => u x * (zeta x ^ a * conj (zeta x) ^ d)) := by
    intro a d
    have hz : ⟪h,mon b a d⟫_ℂ = 0 := inner_left_of_mem_orthogonal
      (subset_span (Set.mem_range.mpr ⟨(a,d),rfl⟩)) hh
    have he : (fun x => ⟪h x,mon b a d x⟫_ℂ) =ᵐ[V]
        (fun x => u x * (zeta x ^ a * conj (zeta x) ^ d)) := by
      filter_upwards [mon_ae b a d] with x hx
      rw [RCLike.inner_apply',hx]
      unfold u
      ring
    erw [L2.inner_def,integral_congr_ae he] at hz
    exact ⟨(L2.integrable_inner (𝕜 := ℂ) _ _).congr he,hz⟩
  let F : Plane₂ → ℂ := fun x => g x / probe b x
  have hF : Measurable F :=
    (Lp.stronglyMeasurable g).measurable.div (Lp.stronglyMeasurable (probe b)).measurable
  have he : (fun x => ⟪h x,g x⟫_ℂ) =ᵐ[V] fun x => u x * F x := by
    filter_upwards [probe_norm b] with x hx
    have hn : probe b x ≠ 0 := norm_pos_iff.mp (hx.symm ▸ Real.exp_pos _)
    rw [RCLike.inner_apply']
    unfold u F
    rw [mul_assoc,mul_div_cancel₀ _ hn]
  have hi : Integrable u V := (Lp.memLp h).star.integrable_mul (Lp.memLp (probe b))
  erw [L2.inner_def,integral_congr_ae he]
  exact complex_density_unique measurable_id hi (vanish_character b h u (fun _ => rfl) hu)
    hF ((L2.integrable_inner (𝕜 := ℂ) h g).congr he)

end Strichartz.Free.Stability.Six
