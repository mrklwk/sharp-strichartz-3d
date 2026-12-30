module

public import Strichartz.FactorFlowCoords
import all Strichartz.FactorFlowCoords

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # The unitary multiplier group in each factor space -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Strichartz.Free.DimFlow
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

abbrev Input (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :=
  Lp ℂ 2 (volume : Measure E)

def phase (t : ℝ) (ξ : E) : ℂ :=
  Complex.exp (((-4*Real.pi^2*t*‖ξ‖^2:ℝ):ℂ)*Complex.I)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem unit_phase (t : ℝ) (ξ : E) : ‖phase t ξ‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem phase_time (s t : ℝ) (ξ : E) : phase (s+t) ξ = phase s ξ * phase t ξ := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

def mult (t : ℝ) (f : Input E) : Input E :=
  MemLp.toLp (fun ξ => phase t ξ * f ξ) (by
    have h : Continuous (phase t : E → ℂ) := by unfold phase; fun_prop
    apply (Lp.memLp f).congr_norm (h.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
    exact Filter.Eventually.of_forall fun ξ => by simp [unit_phase])

theorem mult_ae (t : ℝ) (f : Input E) :
    ⇑(mult t f) =ᵐ[volume] fun ξ => phase t ξ * f ξ :=
  MemLp.coeFn_toLp _

theorem mult_norm (t : ℝ) (f : Input E) : ‖mult t f‖ = ‖f‖ := by
  have he : ∀ᵐ ξ ∂volume, ‖mult t f ξ‖ = ‖f ξ‖ := by
    filter_upwards [mult_ae t f] with ξ h
    rw [h,norm_mul,unit_phase,one_mul]
  exact le_antisymm (Lp.norm_le_norm_of_ae_le (he.mono fun _ h => h.le))
    (Lp.norm_le_norm_of_ae_le (he.mono fun _ h => h.ge))

theorem mult_comp (s t : ℝ) (f : Input E) : mult (s+t) f = mult s (mult t f) := by
  apply Lp.ext
  filter_upwards [mult_ae (s+t) f,mult_ae s (mult t f),mult_ae t f] with ξ ha hb hc
  rw [ha,hb,hc,phase_time,mul_assoc]

theorem mult_zero (f : Input E) : mult 0 f = f := by
  apply Lp.ext
  filter_upwards [mult_ae 0 f] with ξ ha
  simp [ha,phase]

theorem mult_linear (a b : ℂ) (t : ℝ) (f g : Input E) :
    mult t (a • f+b • g) = a • mult t f+b • mult t g := by
  apply Lp.ext
  filter_upwards [mult_ae t (a • f+b • g),mult_ae t f,mult_ae t g,
    Lp.coeFn_add (a • f) (b • g), Lp.coeFn_smul a f,Lp.coeFn_smul b g,
    Lp.coeFn_add (a • mult t f) (b • mult t g),Lp.coeFn_smul a (mult t f),
    Lp.coeFn_smul b (mult t g)] with ξ ha hb hc hd he hf h₁ h₂ h₃
  simp only [ha,hd,h₁,Pi.add_apply,he,hf,h₂,h₃,Pi.smul_apply,hb,hc,smul_eq_mul]
  ring

variable (E) in
def fourier : Input E ≃ₗᵢ[ℂ] Input E := Lp.fourierTransformₗᵢ E ℂ
def flow (t : ℝ) (f : Input E) : Input E := (fourier E).symm (mult t (fourier E f))

theorem flow_norm (t : ℝ) (f : Input E) : ‖flow t f‖ = ‖f‖ := by
  simp [flow,mult_norm]

theorem flow_zero (f : Input E) : flow 0 f = f := by simp [flow,mult_zero]

theorem flow_add (s t : ℝ) (f : Input E) : flow (s+t) f = flow s (flow t f) := by
  simp [flow,mult_comp]

theorem flow_linear (t : ℝ) (a b : ℂ) (f g : Input E) :
    flow t (a • f+b • g) = a • flow t f+b • flow t g := by
  simp only [flow,map_add,map_smul,mult_linear]

theorem flow_real (t a b : ℝ) (f g : Input E) :
    flow t (a • f+b • g) = a • flow t f+b • flow t g := by
  simpa only [Complex.coe_smul] using flow_linear t (a:ℂ) (b:ℂ) f g

theorem continuous_mult (f : Input E) : Continuous fun t => mult t f := by
  apply continuous_iff_continuousAt.mpr
  intro t
  let F := fun (s : ℝ) (ξ : E) => ‖(phase s ξ - phase t ξ) * f ξ‖^2
  have hmeas (s : ℝ) : AEStronglyMeasurable (F s) volume := by
    have hp : Continuous (fun ξ : E => phase s ξ - phase t ξ) := by unfold phase; fun_prop
    have hh : AEStronglyMeasurable (fun ξ : E =>
        ‖(phase s ξ - phase t ξ) * f ξ‖) volume :=
      (hp.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)).norm
    simpa only [F] using hh.fun_pow 2
  have hb (s : ℝ) : ∀ᵐ ξ ∂volume, ‖F s ξ‖ ≤ 4 * ‖f ξ‖^2 := by
    apply Filter.Eventually.of_forall
    intro ξ
    have h := norm_sub_le (phase s ξ) (phase t ξ)
    rw [unit_phase,unit_phase] at h
    dsimp [F]
    rw [abs_of_nonneg (sq_nonneg _),norm_mul,mul_pow]
    exact mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg (phase s ξ - phase t ξ)])
      (sq_nonneg _)
  have hi := L2.integrable_inner (𝕜 := ℝ) f f
  simp only [real_inner_self_eq_norm_sq] at hi
  have hc : Continuous fun s => ∫ ξ, F s ξ := by
    apply continuous_of_dominated hmeas hb (hi.const_mul 4)
    apply Filter.Eventually.of_forall
    intro ξ
    unfold F phase
    fun_prop
  have hdist (s : ℝ) : ‖mult s f - mult t f‖^2 = ∫ ξ, F s ξ := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (mult s f) (mult t f),mult_ae s f,mult_ae t f] with ξ ha hs ht
    simp only [real_inner_self_eq_norm_sq,ha,Pi.sub_apply,hs,ht,F,sub_mul]
  have hk : Continuous fun s => ‖mult s f - mult t f‖ := by
    simpa only [← hdist, Real.sqrt_sq (norm_nonneg _)] using hc.sqrt
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [sub_self,norm_zero] using hk.tendsto t

theorem continuous_flow (f : Input E) : Continuous fun t => flow t f :=
  (fourier E).symm.continuous.comp (continuous_mult (fourier E f))

def evolve (t : ℝ) : Input E ≃ₗᵢ[ℂ] Input E where
  toFun := flow t
  invFun := flow (-t)
  left_inv f := by rw [← flow_add,neg_add_cancel,flow_zero]
  right_inv f := by rw [← flow_add,add_neg_cancel,flow_zero]
  map_add' f g := by simpa using flow_linear t 1 1 f g
  map_smul' c f := by simpa using flow_linear t c 0 f f
  norm_map' := flow_norm t

theorem inner_flow (t : ℝ) (f g : Input E) : ⟪flow t f,flow t g⟫_ℂ = ⟪f,g⟫_ℂ :=
  (evolve t).inner_map_map f g

end Strichartz.Free.DimFlow
