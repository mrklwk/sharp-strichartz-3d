module

public import Strichartz.SixSlotMap
import all Strichartz.SixSlotMap

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Transport of the scalar slot integrands

We first keep the relative plane and the residual energy separate.
The averaged expression needs only the total center and relative energy. -/
noncomputable section
open MeasureTheory Real
open scoped ComplexConjugate
namespace Strichartz.Free.Stability.Six.Scalar

abbrev Full := Plane₂ × Plane₂ × ℝ
abbrev Reduced := Plane₂ × ℝ
def scale (n : ℕ) : ℂ := ↑((√((n:ℝ)+2))⁻¹ * √((n:ℝ)+1))
def center (n : ℕ) (x : Plane₂) := zeta x / (↑√((n:ℝ)+2):ℂ)
def rel (t : Plane₂ × ℝ) := ‖t.1‖^2/2+t.2
def together (n : ℕ) (z : Reduced) := combine ((n:ℝ)+2) z.1 z.2
def full (n : ℕ) (x : Full) := together n (x.1,rel x.2)
def pick (n : ℕ) (x : Full) := center n x.1 + scale n * zeta x.2.1

theorem scale_sq (n : ℕ) : scale n * conj (scale n) = ((n:ℂ)+1)/((n:ℂ)+2) := by
  rw [scale,Complex.conj_ofReal,← sq,← Complex.ofReal_pow,mul_pow,inv_pow,
    Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  push_cast
  rw [div_eq_inv_mul]

theorem center_cont (n : ℕ) : Continuous (center n) :=
  zeta_continuous.div_const _

theorem together_cont (n : ℕ) : Continuous (together n) := by
  unfold together combine
  fun_prop

theorem full_cont (n : ℕ) : Continuous (full n) :=
  (together_cont n).comp (show Continuous (fun z : Full => (z.1,rel z.2)) by unfold rel; fun_prop)

theorem pick_cont (n : ℕ) : Continuous (pick n) :=
  ((center_cont n).comp continuous_fst).add
    (continuous_const.mul (zeta_continuous.comp (continuous_fst.comp continuous_snd)))

def power (n j : ℕ) (f : Phase → ℂ) (x : Full) :=
  (↑‖x.2.1‖:ℂ)^j * f (full n x)
def left (n a b : ℕ) (f : Phase → ℂ) (x : Full) :=
  pick n x ^ a * conj (pick n x) ^ b * f (full n x)
def right (n a b : ℕ) (f : Phase → ℂ) (z : Reduced) :=
  momentPoly (n+2) a b (center n z.1) z.2 * f (together n z)

theorem power_meas (n j : ℕ) {f : Phase → ℂ} (hf : Measurable f) :
    Measurable (power n j f) :=
  Measurable.mul (show Measurable (fun x : Full => (↑‖x.2.1‖:ℂ)^j) by fun_prop)
    (hf.comp (full_cont n).measurable)

theorem left_meas (n a b : ℕ) {f : Phase → ℂ} (hf : Measurable f) :
    Measurable (left n a b f) :=
  (((pick_cont n).pow a).mul ((Complex.continuous_conj.comp (pick_cont n)).pow b)).measurable.mul
    (hf.comp (full_cont n).measurable)

theorem right_meas (n a b : ℕ) {f : Phase → ℂ} (hf : Measurable f) :
    Measurable (right n a b f) := by
  have hc : Continuous (fun z : Reduced => momentPoly (n+2) a b (center n z.1) z.2) := by
    have hu := center_cont n
    unfold momentPoly
    fun_prop
  exact hc.measurable.mul (hf.comp (together_cont n).measurable)

theorem power_eq (n j : ℕ) (f : Phase → ℂ) (y : (stack n).more.α) :
    power n j f (splitSlot n y) =
    (↑‖(splitSlot n y).2.1‖:ℂ)^j * f ((stack n).more.moment y) := by
  rw [split_moment]
  rfl

theorem left_eq (n a b : ℕ) (f : Phase → ℂ) (y : (stack n).more.α) :
    left n a b f (splitSlot n y) =
      zeta y.1^a * conj (zeta y.1)^b * f ((stack n).more.moment y) := by
  rw [split_moment,split_zeta n y]
  rfl

def summary (n : ℕ) (y : (stack n).more.α) :=
  coord ((n:ℝ)+2) ((stack n).more.moment y)

theorem summary_push (n : ℕ) :
    MeasurePreserving (summary n) (stack n).more.μ (V.prod (law n)) := push n

theorem right_eq (n a b : ℕ) (f : Phase → ℂ) (y : (stack n).more.α) :
    right n a b f (summary n y) =
      slotPoly (n+2) a b ((stack n).more.moment y) * f ((stack n).more.moment y) := by
  rw [summary,split_coord,split_poly,split_moment]
  rfl

theorem transfer {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {T : α → β} (h : MeasurePreserving T μ ν)
    {u : β → ℂ} (hu : Measurable u) {v : α → ℂ} (he : ∀ x, u (T x) = v x)
    (hi : Integrable v μ) : Integrable u ν ∧ (∫ x, v x ∂μ) = ∫ y, u y ∂ν := by
  have he' : v = u ∘ T := (funext he).symm
  rw [he'] at hi ⊢
  refine ⟨(h.integrable_comp hu.aestronglyMeasurable).mp hi,?_⟩
  rw [← h.map_eq,integral_map h.measurable.aemeasurable hu.aestronglyMeasurable]
  rfl

end Strichartz.Free.Stability.Six.Scalar
