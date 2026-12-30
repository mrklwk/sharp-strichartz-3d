module

public import Strichartz.StabilityAngles
import all Strichartz.StabilityAngles
public import Mathlib.Analysis.MeanInequalities
import all Mathlib.Analysis.MeanInequalities

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Weighted moduli of the two factors in the integral for (24). -/
noncomputable section
open Real MeasureTheory
open scoped ComplexConjugate
namespace Strichartz.Free.Stability

def leftSlot (k u t : ℝ) := ‖1+(u:ℂ)*phase t‖/k
def rightSlot (k v t : ℝ) := ‖1-(v:ℂ)*conj (phase t)‖/k

private theorem phase_coords (t : ℝ) : (phase t).re = cos t ∧ (phase t).im = sin t := by
  rw [phase,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]
  simp only [Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,Complex.mul_re,
    Complex.mul_im,Complex.I_re,Complex.I_im]; constructor <;> ring

theorem left_sq (k u t : ℝ) : leftSlot k u t ^2 = (1+u^2+2*u*cos t)/k^2 := by
  rw [leftSlot,div_pow,Complex.sq_norm,Complex.normSq_apply]
  simp only [Complex.add_re,Complex.add_im,Complex.one_re,Complex.one_im,Complex.mul_re,
    Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,(phase_coords t).1,(phase_coords t).2]
  congr 1
  linarith only [congrArg (fun y => u^2*y) (sin_sq_add_cos_sq t)]

theorem right_sq (k v t : ℝ) : rightSlot k v t ^2 = (1+v^2-2*v*cos t)/k^2 := by
  rw [rightSlot,div_pow,Complex.sq_norm,Complex.normSq_apply]
  simp only [Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,Complex.mul_re,
    Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.conj_re,Complex.conj_im,
    (phase_coords t).1,(phase_coords t).2]
  congr 1
  linarith only [congrArg (fun y => v^2*y) (sin_sq_add_cos_sq t)]

theorem weights {q w : ℝ} (hq : 0 < q) (hq1 : q < 1) (hw : 0 ≤ w) :
    ∃ u v : ℝ, u*v = w ∧ q*u^2 = (1-q)*w ∧ (1-q)*v^2 = q*w ∧ q*u = (1-q)*v := by
  let E := √(q*(1-q)*w)
  have hq' := sub_pos.mpr hq1
  have he : E^2 = q*(1-q)*w := sq_sqrt (by positivity)
  refine ⟨E/q,E/(1-q),?_,?_,?_,?_⟩
  all_goals field_simp <;> linarith only [he]

theorem osc_le (a b : ℕ) {k : ℝ} (hk : 0 < k) (u v t : ℝ) :
    osc a b (-1/k) u v t ≤ (leftSlot k u t)^a * (rightSlot k v t)^b := by
  refine (Complex.re_le_norm _).trans_eq ?_
  rw [norm_mul,norm_mul,norm_pow,norm_pow,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_div,abs_neg,abs_one,abs_of_pos hk,leftSlot,rightSlot,div_pow,div_pow,div_pow,pow_add]
  ring

theorem mean_power {a b : ℕ} {q x y : ℝ}
    (hq : 0 < q) (hq1 : q < 1) (hq' : ((a:ℝ)+b)*q = a)
    (_hx : 0 ≤ x) (_hy : 0 ≤ y) :
    (x^a*y^b)^2 ≤ (q*x^2+(1-q)*y^2)^(a+b) := by
  have h := Real.geom_mean_le_arith_mean2_weighted hq.le (sub_pos.mpr hq1).le
    (sq_nonneg x) (sq_nonneg y) (by ring)
  have he := pow_le_pow_left₀ (by positivity) h (a+b)
  rw [mul_pow,← Real.rpow_mul_natCast (sq_nonneg _),← Real.rpow_mul_natCast (sq_nonneg _),
    Nat.cast_add,mul_comm q,hq',show (1-q)*((a:ℝ)+b) = b by linarith,
    Real.rpow_natCast,Real.rpow_natCast] at he
  simpa only [mul_pow,← pow_mul,Nat.mul_comm] using he

theorem high_bound {x z : ℝ} {n : ℕ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (hn : 6 ≤ n)
    (h : z^2 ≤ x^n) : z ≤ x^3 := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [← pow_mul]
  exact h.trans (pow_le_pow_of_le_one hx hx1 hn)

theorem seventh_bound {x z : ℝ} {n : ℕ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (hn : 7 ≤ n)
    (h : z^2 ≤ x^n) : z ≤ x^3*(1+x)/2 := by
  apply le_of_sq_le_sq _ (by positivity)
  refine h.trans ((pow_le_pow_of_le_one hx hx1 hn).trans ?_)
  linarith only [mul_nonneg (pow_nonneg hx 6) (sq_nonneg (1-x))]

private theorem osc_cont (a b : ℕ) (r u v : ℝ) : Continuous (osc a b r u v) := by
  unfold osc phase
  fun_prop

private theorem weight_exists {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ((a:ℝ)+b)*q = a := by
  refine ⟨(a:ℝ)/(a+b),by positivity,(div_lt_one (by positivity)).mpr ?_,?_⟩
  · exact lt_add_of_pos_right _ (by positivity)
  · field_simp

theorem angle_two {a b : ℕ} (hab : b ≤ a) (hb : 0 < b) (hn : 10 ≤ a+b) :
    angular a b (-1/2) 3 ≤ 157/256 := by
  obtain ⟨q,hq,hq1,hq'⟩ := weight_exists (hb.trans_le hab) hb
  obtain ⟨u,v,huv,hu,hv,he⟩ := weights hq hq1 (by norm_num : (0:ℝ) ≤ 3)
  have hx : Continuous (leftSlot 2 u) := by unfold leftSlot phase; fun_prop
  have hy : Continuous (rightSlot 2 v) := by unfold rightSlot phase; fun_prop
  rw [← huv,← angle_identity hab]
  refine le_trans ?_ (slot_bound (hb.trans_le hab) hb hn hq hq1 hq' (A := 3/4*(1-2*q)) (B := q*u/2)
    ?_ hx hy (by intro; unfold leftSlot; positivity)
    (by intro; unfold rightSlot; positivity) ?_ ?_)
  · unfold average
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact intervalIntegral.integral_mono_on pi_pos.le
      ((osc_cont _ _ _ _ _).intervalIntegrable _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)
      (fun t _ => osc_le _ _ (by norm_num) _ _ t)
  · linarith only [congrArg (fun z => q*z) hu]
  · intro t
    rw [left_sq,right_sq]
    linarith only [hu,hv,congrArg (fun z => z*cos t) he]
  · intro t
    rw [left_sq]
    linarith only [hu]

def M (k t : ℝ) := (1+(k^2-1)*t)/k^2

theorem angle_high {a b : ℕ} (hab : b ≤ a) (hb : 0 < b)
    {k t : ℝ} (hk : 1 ≤ k) (ht : t ∈ Set.Icc (0:ℝ) 1)
    {Y : ℝ} (hY : ∀ z : ℝ, z^2 ≤ (M k t)^(a+b) → z ≤ Y) :
    angular a b (-1/k) ((k^2-1)*t) ≤ Y := by
  obtain ⟨q,hq,hq1,hq'⟩ := weight_exists (hb.trans_le hab) hb
  have hk' : 0 < k := by linarith
  have hw := mul_nonneg (by nlinarith : 0 ≤ k^2-1) ht.1
  obtain ⟨u,v,huv,hu,hv,he⟩ := weights hq hq1 hw
  rw [← huv,← angle_identity hab]
  have hy : average (fun _ => Y) = Y := by
    simp [average,pi_ne_zero]
  refine le_trans ?_ hy.le
  unfold average
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply intervalIntegral.integral_mono_on pi_pos.le
    ((osc_cont _ _ _ _ _).intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
  intro θ _
  refine (osc_le a b hk' u v θ).trans (hY _ ?_)
  have hx : 0 ≤ leftSlot k u θ := by unfold leftSlot; positivity
  have hy : 0 ≤ rightSlot k v θ := by unfold rightSlot; positivity
  have hp : q*(leftSlot k u θ)^2 + (1-q)*(rightSlot k v θ)^2 = M k t := by
    rw [left_sq,right_sq,M]
    field_simp
    linarith only [hu,hv,congrArg (fun z => z*cos θ) he]
  rw [← hp]
  exact mean_power hq hq1 hq' hx hy

end Strichartz.Free.Stability
