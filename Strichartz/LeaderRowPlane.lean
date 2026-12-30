module

public import Strichartz.LeaderRowSwap
import all Strichartz.LeaderRowSwap

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Averaging complementary swaps in the plane -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Row
open ProductL2 Lens Collision

def mix (θ : ℝ) : Plane₂ →ₗᵢ[ℝ] Plane₂ where
  toFun x := circleMix θ x.fst x.snd
  map_add' x y := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext <;> simp [circleMix] <;> ring
  map_smul' c x := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext <;> simp [circleMix] <;> ring
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖circleMix θ x.fst x.snd‖^2 = ‖x‖^2
    rw [circleMix_norm,WithLp.prod_norm_sq_eq_of_L2 x]
    simp only [Real.norm_eq_abs,sq_abs]

def M (θ : ℝ) (x : Plane) := circleMix θ x.1 x.2
theorem M_pres (θ : ℝ) : MeasurePreserving (M θ) (volume.prod volume) volume :=
  ((mix θ).toLinearIsometryEquiv rfl).measurePreserving.comp plane_coord_preserving

def pull (θ : ℝ) : PlaneH →ₗᵢ[ℂ] K := Lp.compMeasurePreservingₗᵢ ℂ _ (M_pres θ)
def D (θ : ℝ) := Prod.map (M θ) (M θ)
theorem D_pres (θ : ℝ) : MeasurePreserving (D θ)
    ((volume.prod volume).prod (volume.prod volume)) (volume.prod volume) :=
  (M_pres θ).prod (M_pres θ)
def lift (θ : ℝ) : PairH →ₗᵢ[ℂ] Lp ℂ 2 ((volume.prod volume).prod (volume.prod volume) :
    Measure (Plane × Plane)) := Lp.compMeasurePreservingₗᵢ ℂ _ (D_pres θ)

theorem lift_tensor (θ : ℝ) (p q : PlaneH) :
    lift θ (tensor p q) = tensor (pull θ p) (pull θ q) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving (tensor p q) (D_pres θ),
    (D_pres θ).quasiMeasurePreserving.ae (tensor_ae p q),
    tensor_ae (pull θ p) (pull θ q),
    Measure.quasiMeasurePreserving_fst.ae (Lp.coeFn_compMeasurePreserving p (M_pres θ)),
    Measure.quasiMeasurePreserving_snd.ae (Lp.coeFn_compMeasurePreserving q (M_pres θ))]
    with z h₁ h₂ h₃ h₄ h₅
  exact (h₁.trans h₂).trans (h₃.trans (congrArg₂ (· * ·) h₄ h₅)).symm

theorem lift_twist (θ : ℝ) (f : PairH) :
    lift θ (circleTwist θ f) = swap (lift θ f) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving (circleTwist θ f) (D_pres θ),
    (D_pres θ).quasiMeasurePreserving.ae (circleTwist_ae θ f),swap_ae (lift θ f),
    (exchange_preserving (volume : Measure ℝ) (volume : Measure ℝ)).quasiMeasurePreserving.ae
      (Lp.coeFn_compMeasurePreserving f (D_pres θ))] with z h₁ h₂ h₃ h₄
  exact (h₁.trans h₂).trans ((congrArg f (circleReflect_mix θ z.1.1 z.1.2 z.2.1 z.2.2)).trans
    (h₃.trans h₄).symm)

def T (p q r s : PlaneH) (θ : ℝ) := ⟪tensor p q,circleTwist θ (tensor r s)⟫_ℂ
theorem lift_T (p q r s : PlaneH) (θ : ℝ) :
    T p q r s θ =
    ⟪tensor (pull θ p) (pull θ q), swap (tensor (pull θ r) (pull θ s))⟫_ℂ := by
  rw [T,← (lift θ).inner_map_map,lift_twist,lift_tensor,lift_tensor]

local notation "S" => (generators Plane₂)

theorem avg_T {v : E} (hv : ‖v‖ = 1) (p q r s : PlaneH) :
    Integrable (T p q r s) angle ∧
    (∫ θ, T p q r s θ ∂angle) = ⟪pairProj S p q,pairProj S r s⟫_ℂ := by
  have h := exchange_projection p q r s v v v v
  unfold T
  simpa only [exchangeCoeff_circle,sqE,hv,one_pow,Complex.ofReal_one,one_mul,T] using h

set_option maxHeartbeats 800000 in
theorem pair_diagonal {v : E} (hv : ‖v‖ = 1) {p q : PlaneH}
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (ho : ⟪q,p⟫_ℂ = 0) :
    2*‖pairProj S p q‖^2 ≤ ‖pairProj S q q‖^2 + 1/2 := by
  obtain ⟨h₁,e₁⟩ := avg_T hv p q p q
  obtain ⟨h₂,e₂⟩ := avg_T hv p q q p
  obtain ⟨h₃,e₃⟩ := avg_T hv q q q q
  have hi := integral_mono (h₁.re.add h₂.re) (h₃.re.add (integrable_const (1/2:ℝ)))
    (by
      intro θ
      simp only [Pi.add_apply,lift_T]
      exact swap_bound (p := pull θ p) (q := pull θ q)
        ((pull θ).norm_map p |>.trans hp) ((pull θ).norm_map q |>.trans hq)
        (((pull θ).inner_map_map q p).trans ho))
  rw [integral_add' h₁.re h₂.re, integral_add' h₃.re (integrable_const _)] at hi
  have he (f : PairH) : ⟪f,f⟫_ℂ = ((‖f‖^2 : ℝ):ℂ) := by
    rw [inner_self_eq_norm_sq_to_K,Complex.ofReal_pow]; rfl
  erw [integral_re h₁,integral_re h₂,integral_re h₃,e₁,e₂,e₃,← pair_exchange S p q,
    he,he,integral_const,probReal_univ,one_smul] at hi
  rw [two_mul]
  exact hi

end Strichartz.Free.Row
