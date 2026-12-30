module

public import Strichartz.OscForms
import all Strichartz.OscForms
public import Strichartz.OscBin
import all Strichartz.OscBin

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-!
# The bounded spectral form for the diagonal oscillator integral

The coefficients are real and lie between zero and one. Parseval for the
line-valued polar projections therefore controls the series on the full
Hilbert space. On coherent plane packets it is the binomial kernel.
-/
noncomputable section
open MeasureTheory Finset
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Gauss.Signed.Coordinates
open Projection.Schur ProductL2
open Stability.Hermite (mon)

variable {a : ℂ} {p : PlaneH} {hp : Width a p} (w : Coordinates hp)

def coeff (i : ℕ × ℕ) : ℝ :=
  entry y (max i.1 i.2 - min i.1 i.2) (min i.1 i.2) (min i.1 i.2)

theorem coeff_bound (i : ℕ × ℕ) : ‖(coeff i : ℂ)‖ ≤ 1 := by
  have h₀ : 0 ≤ y := by norm_num [y]
  have h₁ : y ≤ 1 := by norm_num [y]
  rw [coeff,Complex.norm_real,Real.norm_of_nonneg (entry_nn h₀ h₁ _ _ _)]
  refine entry_max h₀ h₁ (Nat.zero_le _) ?_ _
  intro k hk
  have : k = 0 := by omega
  simp [this,atom]

def spectralTerm (f g : H) (i : ℕ × ℕ) : ℂ :=
  (coeff i : ℂ) * ⟪project (w.polar i) f,project (w.polar i) g⟫_ℂ

theorem term_bound (f g : H) (i : ℕ × ℕ) :
    ‖w.spectralTerm f g i‖ ≤ ‖project (w.polar i) f‖ * ‖project (w.polar i) g‖ := by
  rw [spectralTerm,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (coeff_bound i)).trans
    (norm_inner_le_norm _ _)

theorem finite_bound (f g : H) (s : Finset (ℕ × ℕ)) :
    ∑ i ∈ s, ‖w.spectralTerm f g i‖ ≤ ‖f‖ * ‖g‖ := by
  have h (x : H) : Real.sqrt (∑ i ∈ s, ‖project (w.polar i) x‖^2) ≤ ‖x‖ := by
    have ht := project_tight w.polar_tight x
    have hs := ht.summable.sum_le_tsum s (fun _ _ => sq_nonneg _)
    rw [ht.tsum_eq] at hs
    exact (Real.sqrt_le_sqrt hs).trans_eq (Real.sqrt_sq (norm_nonneg _))
  refine (sum_le_sum (fun i _ => w.term_bound f g i)).trans ?_
  refine (Real.sum_mul_le_sqrt_mul_sqrt s (fun i => ‖project (w.polar i) f‖)
    (fun i => ‖project (w.polar i) g‖)).trans ?_
  exact mul_le_mul (h f) (h g) (Real.sqrt_nonneg _) (norm_nonneg _)

theorem terms_summable (f g : H) : Summable (w.spectralTerm f g) :=
  Summable.of_norm_bounded
    (summable_of_sum_le (fun _ => norm_nonneg _) (w.finite_bound f g))
    (fun _ => le_rfl)

def spectral : Form where
  val f g := ∑' i, w.spectralTerm f g i
  swap f g := by
    rw [Complex.conj_tsum]
    exact tsum_congr fun i => by
      rw [spectralTerm,spectralTerm,map_mul,Complex.conj_ofReal,inner_conj_symm]
  add f g h := by
    rw [← (w.terms_summable f g).tsum_add (w.terms_summable f h)]
    exact tsum_congr fun i => by
      simp only [spectralTerm,project,map_add,inner_add_right,mul_add]
  smul f g c := by
    rw [← tsum_mul_left]
    exact tsum_congr fun i => by
      simp only [spectralTerm,project,map_smul,inner_smul_right,mul_left_comm]
  bound f := by
    refine ⟨‖f‖,fun g hg => ?_⟩
    refine (norm_tsum_le_tsum_norm (w.terms_summable f g).norm).trans ?_
    refine le_of_tendsto (w.terms_summable f g).norm.hasSum ?_
    exact Filter.Eventually.of_forall fun s => (w.finite_bound f g s).trans_eq (by rw [hg,mul_one])

theorem spectral_sum (f g : H) :
    HasSum (fun i : ℕ × ℕ =>
      (entry y (max i.1 i.2 - min i.1 i.2) (min i.1 i.2) (min i.1 i.2):ℂ) *
        ⟪project (w.polar i) f,project (w.polar i) g⟫_ℂ) (w.spectral.val f g) :=
  (w.terms_summable f g).hasSum

theorem spectral_bound (f g : H) : ‖w.spectral.val f g‖ ≤ ‖f‖ * ‖g‖ := by
  refine (norm_tsum_le_tsum_norm (w.terms_summable f g).norm).trans ?_
  exact le_of_tendsto (w.terms_summable f g).norm.hasSum
    (Filter.Eventually.of_forall (w.finite_bound f g))

private theorem mon_pair (x z : ℂ) (i : ℕ) :
    conj (mon x i) * mon z i = (conj x * z)^i / (i.factorial:ℂ) := by
  rw [mon,mon,map_div₀,map_pow,Complex.conj_ofReal,div_mul_div_comm,← sq,
    ← Complex.ofReal_pow,Real.sq_sqrt (Nat.cast_nonneg _),Complex.ofReal_natCast,mul_pow]

theorem spectral_pulse (x y u v : ℂ) (f g : LineH) :
    w.spectral.val (separatedInput (w.pulse x y) f) (separatedInput (w.pulse u v) g) =
      let A := conj (minus x y) * minus u v
      let B := conj (plus x y) * plus u v
      let r : ℂ := ↑Projection.Schur.y
      Complex.exp ((1-r)*(A+B)) *
        (∑' k : ℕ, (r^2*A*B)^k / (k.factorial:ℂ)^2) * ⟪f,g⟫_ℂ := by
  refine (w.spectral_sum _ _).unique ?_
  refine ((entry_kernel Projection.Schur.y (conj (minus x y) * minus u v)
    (conj (plus x y) * plus u v)).mul_right ⟪f,g⟫_ℂ).congr_fun fun i => ?_
  rw [Angular.project_product,Angular.project_product,w.polar_pulse,w.polar_pulse,
    inner_smul_left,inner_smul_right,map_mul]
  rw [← mon_pair,← mon_pair]
  ring

private theorem project_scale (c : ℂ) (e : PlaneH) (G : H) :
    project (c • e) G = conj c • project e G := by
  apply ext_inner_right ℂ
  intro v
  have hs : separatedInput (c • e) v = c • separatedInput e v := by
    simp only [separatedInput,← tensorMap_apply,map_smul,LinearMap.smul_apply]
  rw [project_inner,hs,inner_smul_right,inner_smul_left,starRingEnd_self_apply,project_inner]

private theorem polar_place (i : ℕ × ℕ) :
    (Angular.place (Angular.cart.symm i)).1 = min i.1 i.2 ∧
    (Angular.place (Angular.cart.symm i)).2.1 = max i.1 i.2 - min i.1 i.2 := by
  dsimp only [Angular.place,Angular.cart,Equiv.coe_fn_symm_mk]
  split <;> dsimp only <;> omega

theorem spectral_diagonal {N : ℕ} {G : H} (hG : G ∈ w.spaceSpan N) :
    w.spectral.val G G = ↑(w.diagonalSum N G) := by
  have hi : Function.Injective Angular.place := Function.LeftInverse.injective Angular.index_place
  have hs : HasSum (fun d : Mode => entry y d.2.1 d.1 d.1 * ‖project (w.modes d) G‖^2)
      (w.diagonalSum N G) := by
    simpa only [Planar.diagonal_eq] using w.diagonal_sum hG
  have hv : HasSum (fun k : Angular.Energy =>
      entry y (Angular.place k).2.1 (Angular.place k).1 (Angular.place k).1 *
        ‖project (w.modes (Angular.place k)) G‖^2) (w.diagonalSum N G) := by
    refine (hi.hasSum_iff (f := fun d => entry y d.2.1 d.1 d.1 *
      ‖project (w.modes d) G‖^2) ?_).mpr hs
    intro d h
    have h' : d.2.1 = 0 ∧ d.2.2 = 1 := by
      by_contra hn
      exact h ⟨Angular.index d,Angular.place_index d hn⟩
    simp [modes,Angular.mode,h',project_zero]
  have ht := Complex.hasSum_ofReal.mpr (Angular.cart.symm.hasSum_iff.mpr hv)
  refine (w.spectral_sum G G).unique (ht.congr_fun fun i => ?_)
  simp only [Function.comp_apply,(polar_place i).1,(polar_place i).2,Complex.ofReal_mul,
    Complex.ofReal_pow,inner_self_eq_norm_sq_to_K,polar,project_scale,norm_smul,
    Complex.norm_conj,norm_pow,norm_neg,norm_one,one_pow,one_mul]
  rfl

end Strichartz.Free.Gauss.Signed.Coordinates
