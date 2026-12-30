module

public import Strichartz.SharpGaussTilt
import all Strichartz.SharpGaussTilt

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Finite-dimensional Gaussian moment data

The five real features are the constant, the squared radius and the
coordinates in an orthonormal basis. Their ordered pair products span
all the powers used in the first and second variations. Pairing against
the corresponding weighted Gaussians gives a single continuous linear
map on the original complex Hilbert space.
-/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Gauss
namespace Statistics

abbrev Index := Option (Option (Fin (Module.finrank ℝ R3)))
abbrev Target := Index × Index → ℂ

def feature : Index → R3 → ℂ
  | none => fun _ => 1
  | some none => fun x => (↑‖x‖:ℂ)^2
  | some (some i) => fun x => ↑(inner ℝ (stdOrthonormalBasis ℝ R3 i) x)

private theorem feature_cont (i : Index) : Continuous (feature i) := by
  rcases i with _|(_|i) <;> simp only [feature] <;> fun_prop

private theorem feature_bound (i : Index) (x : R3) : ‖feature i x‖ ≤ 1+‖x‖^2 := by
  rcases i with _|(_|i)
  · rw [feature,norm_one]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · rw [feature,norm_pow,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]
    exact le_add_of_nonneg_left zero_le_one
  · rw [feature,Complex.norm_real]
    apply (norm_inner_le_norm _ _).trans
    rw [(stdOrthonormalBasis ℝ R3).orthonormal.norm_eq_one,one_mul]
    linarith only [sq_nonneg (‖x‖-1/2)]

private def coeff (a b : ℂ) (L : R3 →L[ℝ] ℂ) : Index → ℂ
  | none => b
  | some none => a
  | some (some i) => L (stdOrthonormalBasis ℝ R3 i)

private theorem expand (a b : ℂ) (L : R3 →L[ℝ] ℂ) (x : R3) :
    a*(↑‖x‖:ℂ)^2 + L x + b = ∑ i, coeff a b L i * feature i x := by
  have he := congrArg L ((stdOrthonormalBasis ℝ R3).sum_repr' x)
  rw [map_sum] at he
  simp only [map_smul,Complex.real_smul,mul_comm _ (L _)] at he
  simp only [Fintype.sum_option,coeff,feature,mul_one,he]
  ring

def basisFn (p : Index × Index) (x : R3) :=
  feature p.1 x * feature p.2 x

private theorem expand_power (a b : ℂ) (L : R3 →L[ℝ] ℂ) (k : ℕ) (hk : k ≤ 2) :
    ∃ c : Index × Index → ℂ, ∀ x : R3,
      (a*(↑‖x‖:ℂ)^2 + L x + b)^k = ∑ p, c p * basisFn p x := by
  let T := fun x : R3 => a*(↑‖x‖:ℂ)^2 + L x + b
  have h (n : ℕ) (hn : n ≤ 1) :
      ∃ d : Index → ℂ, ∀ x, T x ^ n = ∑ i, d i * feature i x := by
    rcases n with _|n
    · refine ⟨coeff 0 1 0,fun x => ?_⟩
      simpa only [pow_zero,zero_mul,_root_.zero_apply,zero_add] using (expand 0 1 0 x)
    · have he : n = 0 := by omega
      subst n
      exact ⟨coeff a b L,fun x => by rw [pow_one]; exact expand a b L x⟩
  obtain ⟨u,hu⟩ := h (min k 1) (min_le_right _ _)
  obtain ⟨v,hv⟩ := h (k-min k 1) (by omega)
  refine ⟨fun p => u p.1 * v p.2,fun x => ?_⟩
  change T x ^ k = _
  conv_lhs => rw [show k = min k 1 + (k-min k 1) by omega,pow_add,hu,hv]
  rw [Fintype.sum_prod_type,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold basisFn
  ring

private theorem square_exp {r : ℝ} (hr : 0 < r) (t : ℝ) (ht : 0 ≤ t) :
    t^2 ≤ (2/r)^2 * Real.exp (r*t) := by
  have h : t ≤ 2/r * Real.exp (r*t/2) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hr]
    linarith only [Real.add_one_le_exp (r*t/2)]
  have he := pow_le_pow_left₀ ht h 2
  rw [mul_pow,sq (Real.exp _),← Real.exp_add,add_halves] at he
  exact he

variable {g : H}

theorem weighted (hg : Gaussian g) (p : Index × Index) :
    MemLp (fun x => g x * basisFn p x) 2 volume := by
  obtain ⟨r,hr,hm⟩ := tilt_exp hg 1 1 0
  have hnorm (x : R3) : ‖1 * (↑‖x‖:ℂ)^2 + (0 : R3 →L[ℝ] ℂ) x + 1‖ = 1+‖x‖^2 := by
    rw [one_mul,_root_.zero_apply,add_zero,← Complex.ofReal_pow,
      ← Complex.ofReal_one,← Complex.ofReal_add,Complex.norm_real,Real.norm_of_nonneg (by positivity),
      add_comm]
  simp_rw [hnorm] at hm
  have hc : Continuous (basisFn p) := (feature_cont p.1).mul (feature_cont p.2)
  refine (hm.const_mul (↑((2/r)^2 : ℝ):ℂ)).mono
    (((Lp.stronglyMeasurable g).measurable.mul hc.measurable).aestronglyMeasurable) ?_
  filter_upwards with x
  rw [norm_mul,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg (sq_nonneg _),Real.norm_of_nonneg (Real.exp_pos _).le,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine le_trans ?_ (square_exp hr _ (by positivity))
  rw [basisFn,norm_mul,sq]
  exact mul_le_mul (feature_bound _ _) (feature_bound _ _) (norm_nonneg _) (by positivity)

def measure (hg : Gaussian g) : H →L[ℂ] Target :=
  ContinuousLinearMap.pi fun p => innerSL ℂ ((weighted hg p).toLp _)

private theorem entry (hg : Gaussian g) (v : H) (p : Index × Index) :
    Integrable (fun x => ⟪v x,g x⟫_ℂ * basisFn p x) ∧
    (∫ x, ⟪v x,g x⟫_ℂ * basisFn p x) = conj (measure hg v p) := by
  let w := (weighted hg p).toLp _
  have he : (fun x => ⟪v x,w x⟫_ℂ) =ᵐ[volume] fun x => ⟪v x,g x⟫_ℂ * basisFn p x := by
    filter_upwards [(weighted hg p).coeFn_toLp] with x hx
    change w x = _ at hx
    rw [hx,RCLike.inner_apply',RCLike.inner_apply',mul_assoc]
  refine ⟨(L2.integrable_inner (𝕜 := ℂ) v w).congr he,?_⟩
  change _ = conj ⟪w,v⟫_ℂ
  rw [inner_conj_symm,L2.inner_def]
  exact integral_congr_ae he.symm

theorem all_powers (hg : Gaussian g) (v : H) (a b : ℂ) (L : R3 →L[ℝ] ℂ)
    (k : ℕ) (hk : k ≤ 2) :
    Integrable (fun x => ⟪v x,g x⟫_ℂ * (a * (↑‖x‖:ℂ)^2 + L x + b)^k) ∧
      ∃ C : Target → ℂ, ∀ y : H,
      (∫ x, ⟪y x,g x⟫_ℂ * (a * (↑‖x‖:ℂ)^2 + L x + b)^k) = C (measure hg y) := by
  obtain ⟨c,hc⟩ := expand_power a b L k hk
  have hi (y : H) (p : Index × Index) :
      Integrable (fun x => c p * (⟪y x,g x⟫_ℂ * basisFn p x)) :=
    (entry hg y p).1.const_mul _
  have he (y : H) : (fun x => ⟪y x,g x⟫_ℂ * (a * (↑‖x‖:ℂ)^2 + L x + b)^k) =
      fun x => ∑ p, c p * (⟪y x,g x⟫_ℂ * basisFn p x) := by
    funext x
    rw [hc,Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => mul_left_comm _ _ _
  rw [he v]
  refine ⟨integrable_finsetSum _ (fun p _ => hi v p),fun z => ∑ p, c p * conj (z p),?_⟩
  intro y
  rw [show (∫ x, ⟪y x,g x⟫_ℂ * (a * (↑‖x‖:ℂ)^2 + L x + b)^k) =
    ∫ x, ∑ p, c p * (⟪y x,g x⟫_ℂ * basisFn p x) from congrArg (fun f => ∫ x, f x) (he y),
    integral_finsetSum _ (fun p _ => hi y p)]
  refine Finset.sum_congr rfl fun p _ => ?_
  exact (integral_const_mul (μ := (volume : Measure R3)) (c p)
    (fun x => ⟪y x,g x⟫_ℂ * basisFn p x)).trans
      (congrArg (fun z => c p * z) (entry hg y p).2)

end Statistics

theorem statistics_integrable {g : H} (hg : Gaussian g) (v : H)
    (a b : ℂ) (L : R3 →L[ℝ] ℂ) (k : ℕ) (hk : k ≤ 2) :
    Integrable (fun x => ⟪v x,g x⟫_ℂ * (a * (↑‖x‖:ℂ)^2 + L x + b)^k) :=
  (Statistics.all_powers hg v a b L k hk).1

theorem finite_statistics {g : H} (hg : Gaussian g) :
    ∃ (F : Type) (_ : NormedAddCommGroup F) (_ : NormedSpace ℂ F) (_ : FiniteDimensional ℂ F)
      (A : H →L[ℂ] F), ∀ v y : H, A v = A y → ∀ (a b : ℂ) (L : R3 →L[ℝ] ℂ) (k : ℕ),
      k ≤ 2 → (∫ x, ⟪v x,g x⟫_ℂ * (a * (↑‖x‖:ℂ)^2 + L x + b)^k) =
        ∫ x, ⟪y x,g x⟫_ℂ * (a * (↑‖x‖:ℂ)^2 + L x + b)^k := by
  refine ⟨Statistics.Target,inferInstance,inferInstance,inferInstance,Statistics.measure hg,?_⟩
  intro v y he a b L k hk
  obtain ⟨C,hC⟩ := (Statistics.all_powers hg v a b L k hk).2
  rw [hC,hC,he]

end Strichartz.Free.Gauss
