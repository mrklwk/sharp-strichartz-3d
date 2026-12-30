module

public import Strichartz.SixProbeGauss
import all Strichartz.SixProbeGauss

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Holomorphic variation of a tilted Gaussian against arbitrary L² data -/
noncomputable section
open MeasureTheory Real Metric Filter
open scoped InnerProductSpace ComplexConjugate Topology
namespace Strichartz.Free.Stability.SixProbe

private theorem size (x : Plane₂) : ‖x‖ ≤ 1+‖x‖^2 := by nlinarith [sq_nonneg (‖x‖-1)]

private theorem linear (L : Plane₂ →L[ℝ] ℂ) (b : ℂ) (x : Plane₂) :
    ‖b * L x‖ ≤ ‖b‖*‖L‖*(1+‖x‖^2) := by
  rw [norm_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((L.le_opNorm x).trans
    (mul_le_mul_of_nonneg_left (size x) (norm_nonneg _))) (norm_nonneg _)

private theorem exp_comparison (L : Plane₂ →L[ℝ] ℂ) (x : Plane₂)
    {a b a₀ b₀ : ℂ} {δ : ℝ} (ha : a.re ≤ a₀.re + δ) (hb : ‖b-b₀‖*‖L‖ ≤ δ) :
    ‖Complex.exp (a*(↑‖x‖:ℂ)^2 + b*L x)‖ * Real.exp (δ*‖x‖^2) ≤
      Real.exp δ * ‖Complex.exp (↑(a₀.re+3*δ)*(↑‖x‖:ℂ)^2 + b₀*L x)‖ := by
  have hs := (Complex.re_le_norm _).trans ((linear L (b-b₀) x).trans
    (mul_le_mul_of_nonneg_right hb (by positivity)))
  rw [sub_mul,Complex.sub_re] at hs
  rw [Complex.norm_exp,Complex.norm_exp,← Real.exp_add,← Real.exp_add]
  apply Real.exp_le_exp.mpr
  rw [← Complex.ofReal_pow,Complex.add_re,Complex.add_re,Complex.mul_re a,
    Complex.mul_re (↑(a₀.re+3*δ):ℂ)]
  simp only [Complex.ofReal_im,Complex.ofReal_re,mul_zero,sub_zero]
  linarith only [hs,mul_le_mul_of_nonneg_right ha (sq_nonneg ‖x‖)]

private theorem speed (L : Plane₂ →L[ℝ] ℂ) (x : Plane₂)
    {a' b' : ℂ} {M δ : ℝ} (hδ : 0 < δ) (h : ‖a'‖ + ‖b'‖*‖L‖ ≤ M) :
    ‖a' * (↑‖x‖:ℂ)^2 + b'*L x‖ ≤ M*(1+δ⁻¹)*Real.exp (δ*‖x‖^2) := by
  have hM : 0 ≤ M := (by positivity : 0 ≤ ‖a'‖+‖b'‖*‖L‖).trans h
  have hs := Real.add_one_le_exp (δ*‖x‖^2)
  have hu : 1 ≤ Real.exp (δ*‖x‖^2) := Real.one_le_exp (by positivity)
  have hv : ‖x‖^2 ≤ δ⁻¹*Real.exp (δ*‖x‖^2) := by rw [le_inv_mul_iff₀ hδ]; linarith only [hs]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg x)]
  refine (add_le_add le_rfl (linear L b' x)).trans ?_
  calc
    _ ≤ M * (1+‖x‖^2) := by
      linarith only [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ 1+‖x‖^2),norm_nonneg a']
    _ ≤ _ := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hM
      linarith only [hu,hv]

def F (g p : PlaneH) (y : Plane₂) (L : Plane₂ →L[ℝ] ℂ) (A B : ℂ) (x : Plane₂) :=
  ⟪g x,p x⟫_ℂ * Complex.exp (A*(↑‖x-y‖:ℂ)^2 + B*L (x-y))

theorem F_eq (g p : PlaneH) (y : Plane₂) (L : Plane₂ →L[ℝ] ℂ) (A B : ℂ) (x : Plane₂) :
    F g p y L A B x = ⟪g x,tilt p y L A B x⟫_ℂ := by
  simp only [F,tilt,RCLike.inner_apply]
  ring

variable {p : PlaneH} {r : ℝ} {y : Plane₂}

theorem F_finite (g : PlaneH) (L : Plane₂ →L[ℝ] ℂ) (h : centered p r y)
    (hr : 0 < r) {A : ℂ} (ha : 0 < r-2*A.re) (B : ℂ) : Integrable (F g p y L A B) := by
  refine (L2.integrable_inner (𝕜 := ℂ) g (probe p y L A B)).congr ?_
  filter_upwards [probe_ae (mem_tilt h hr ha B L)] with x hx
  rw [F_eq,hx]

theorem F_integral (g : PlaneH) (L : Plane₂ →L[ℝ] ℂ) (h : centered p r y)
    (hr : 0 < r) {A : ℂ} (ha : 0 < r-2*A.re) (B : ℂ) :
    (∫ x, F g p y L A B x) = ⟪g,probe p y L A B⟫_ℂ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [probe_ae (mem_tilt h hr ha B L)] with x hx
  rw [F_eq,hx]

private theorem deriv_dominated (g p : PlaneH) (y : Plane₂) (L : Plane₂ →L[ℝ] ℂ) (x : Plane₂)
    {a b a₀ b₀ a' b' : ℂ} {δ M : ℝ} (ha : a.re ≤ a₀.re + δ) (hb : ‖b-b₀‖*‖L‖ ≤ δ)
    (hδ : 0 < δ) (h : ‖a'‖ + ‖b'‖*‖L‖ ≤ M) :
    ‖F g p y L a b x * (a' * (↑‖x-y‖:ℂ)^2 + b'*L (x-y))‖ ≤
      (M*(1+δ⁻¹)*Real.exp δ) * ‖F g p y L ↑(a₀.re+3*δ) b₀ x‖ := by
  have hM : 0 ≤ M := (by positivity : 0 ≤ ‖a'‖+‖b'‖*‖L‖).trans h
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_left (speed L (x-y) hδ h) (norm_nonneg _)).trans ?_
  unfold F
  rw [norm_mul,norm_mul]
  have hc := exp_comparison L (x-y) ha hb
  linarith only [mul_le_mul_of_nonneg_left hc
    (by positivity : 0 ≤ M*(1+δ⁻¹)*‖⟪g x,p x⟫_ℂ‖)]

theorem probe_deriv (g : PlaneH) (L : Plane₂ →L[ℝ] ℂ) (h : centered p r y) (hr : 0 < r)
    {A B : ℂ → ℂ} {s : Set ℂ} {z : ℂ} (hs : IsOpen s) (hz : z ∈ s)
    (hA : DifferentiableOn ℂ A s) (hB : DifferentiableOn ℂ B s)
    (ha : ∀ w ∈ s, 0 < r - 2*(A w).re) :
    let G := fun x => F g p y L (A z) (B z) x *
      (deriv A z * (↑‖x-y‖:ℂ)^2 + deriv B z * L (x-y))
    Integrable G ∧ HasDerivAt (fun w => ⟪g,probe p y L (A w) (B w)⟫_ℂ) (∫ x, G x) z := by
  let f := fun w => F g p y L (A w) (B w)
  let G := fun w x => f w x * (deriv A w * (↑‖x-y‖:ℂ)^2 + deriv B w * L (x-y))
  have hf (w) (hw : w ∈ s) : Integrable (f w) := F_finite g L h hr (ha _ hw) _
  have hm : AEStronglyMeasurable (G z) volume :=
    (hf z hz).1.mul (Continuous.aestronglyMeasurable (by fun_prop))
  let δ := (r-2*(A z).re)/8
  have hδ : 0 < δ := div_pos (ha z hz) (by norm_num)
  let M := ‖deriv A z‖ + ‖deriv B z‖*‖L‖ + 1
  have hA' := (hA.deriv hs).continuousOn.continuousAt (hs.mem_nhds hz)
  have hB' := (hB.deriv hs).continuousOn.continuousAt (hs.mem_nhds hz)
  have hA₀ := hA.continuousOn.continuousAt (hs.mem_nhds hz)
  have hB₀ := hB.continuousOn.continuousAt (hs.mem_nhds hz)
  have haa : ContinuousAt (fun w => (A w).re) z :=
    Complex.continuous_re.continuousAt.comp hA₀
  have hbb : ContinuousAt (fun w => ‖B w-B z‖*‖L‖) z := by fun_prop
  have hcc : ContinuousAt (fun w => ‖deriv A w‖+‖deriv B w‖*‖L‖) z := by fun_prop
  let S := {w | w ∈ s ∧ (A w).re ≤ (A z).re + δ ∧ ‖B w-B z‖*‖L‖ ≤ δ ∧
    ‖deriv A w‖+‖deriv B w‖*‖L‖ ≤ M}
  have hS : S ∈ 𝓝 z := by
    have h₁ := haa.eventually (gt_mem_nhds (show (A z).re < (A z).re+δ by linarith))
    have h₂ := hbb.eventually (gt_mem_nhds (show ‖B z-B z‖*‖L‖ < δ by simpa using hδ))
    have h₃ := hcc.eventually (gt_mem_nhds
      (show ‖deriv A z‖ + ‖deriv B z‖*‖L‖ < M by unfold M; linarith))
    filter_upwards [hs.mem_nhds hz,h₁,h₂,h₃] with w hw h₁ h₂ h₃
    exact ⟨hw,le_of_lt h₁,le_of_lt h₂,le_of_lt h₃⟩
  have hw : 0 < r-2*(↑((A z).re+3*δ):ℂ).re := by
    rw [Complex.ofReal_re]
    unfold δ
    linarith only [ha z hz]
  have hi := (F_finite g L h hr hw (B z)).norm.const_mul (M*(1+δ⁻¹)*Real.exp δ)
  have hd : ∀ᵐ x ∂volume, ∀ w ∈ S, HasDerivAt (f · x) (G w x) w := by
    refine ae_of_all _ fun x w hw => ?_
    have h₁ := (hA.differentiableAt (hs.mem_nhds hw.1)).hasDerivAt
    have h₂ := (hB.differentiableAt (hs.mem_nhds hw.1)).hasDerivAt
    simpa only [f,G,F,Pi.add_apply,Pi.add_def,mul_assoc] using
      (((h₁.mul_const ((↑‖x-y‖:ℂ)^2)).add (h₂.mul_const (L (x-y)))).cexp.const_mul ⟪g x,p x⟫_ℂ)
  have hr' := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := f) (F' := G)
    hS (Filter.eventually_of_mem (hs.mem_nhds hz) fun w hw => (hf w hw).1) (hf z hz) hm
      (ae_of_all _ fun x w hw => deriv_dominated g p y L x hw.2.1 hw.2.2.1 hδ hw.2.2.2) hi hd
  refine ⟨hr'.1,hr'.2.congr_of_eventuallyEq ?_⟩
  filter_upwards [hs.mem_nhds hz] with w hw
  exact (F_integral g L h hr (ha _ hw) _).symm

def slopeFn (p : PlaneH) (y : Plane₂) (L : Plane₂ →L[ℝ] ℂ) (a : ℂ) (x : Plane₂) :=
  p x * (a * (↑‖x-y‖:ℂ)^2 + L (x-y))

open scoped Classical in
def slope (p : PlaneH) (y : Plane₂) (L : Plane₂ →L[ℝ] ℂ) (a : ℂ) : PlaneH :=
  if h : MemLp (slopeFn p y L a) 2 volume then h.toLp _ else 0

theorem slope_ae (h : centered p r y) (hr : 0 < r) (L : Plane₂ →L[ℝ] ℂ) (a : ℂ) :
    ∀ᵐ x ∂volume, slope p y L a x = p x * (a * (↑‖x-y‖:ℂ)^2 + L (x-y)) := by
  let δ := r/4
  have hδ : 0 < δ := by unfold δ; positivity
  have hb := mem_tilt h hr (show 0 < r-2*(↑δ:ℂ).re by simp [δ]; linarith) 0 L
  let M := ‖a‖ + ‖(1:ℂ)‖*‖L‖
  have hm : MemLp (slopeFn p y L a) 2 volume := by
    refine (hb.norm.const_mul (M*(1+δ⁻¹))).mono'
      ((Lp.aestronglyMeasurable p).mul (Continuous.aestronglyMeasurable (by fun_prop))) ?_
    filter_upwards with x
    have hs := speed L (x-y) (a' := a) (b' := 1) hδ (show M ≤ M from le_rfl)
    rw [one_mul,← Complex.ofReal_pow] at hs
    rw [slopeFn,tilt,norm_mul,norm_mul,zero_mul,add_zero,Complex.norm_exp,← Complex.ofReal_pow,
      ← Complex.ofReal_mul,Complex.ofReal_re,mul_left_comm (M*(1+δ⁻¹))]
    exact mul_le_mul_of_nonneg_left hs (norm_nonneg _)
  rw [slope,dif_pos hm]
  exact hm.coeFn_toLp

end Strichartz.Free.Stability.SixProbe
