module

public import Strichartz.SliceDerivative
import all Strichartz.SliceDerivative
public import Strichartz.SliceArc
import all Strichartz.SliceArc

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Sharp planar Sobolev inequality by slicing. -/
noncomputable section
open Real MeasureTheory
namespace Strichartz.Slice

variable {f : ℝ × ℝ → ℝ}

def slope (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :=
  √(((fderiv ℝ f p) (1,0))^2 + ((fderiv ℝ f p) (0,1))^2)

theorem slope_cont (hf : ContDiff ℝ 1 f) : Continuous (slope f) :=
  (((partial_continuous hf (1,0)).pow 2).add ((partial_continuous hf (0,1)).pow 2)).sqrt

theorem slope_compact (hs : HasCompactSupport f) : HasCompactSupport (slope f) := by
  have h : HasCompactSupport (fun p => ((fderiv ℝ f p) (1,0))^2 + ((fderiv ℝ f p) (0,1))^2) := by
    simp only [sq]
    exact (partial_compact hs (1,0)).mul_right.add (partial_compact hs (0,1)).mul_right
  exact h.comp_left (g := Real.sqrt) sqrt_zero

def marginal (f : ℝ × ℝ → ℝ) (x : ℝ) := ∫ y, f (x,y)

theorem marginal_nn (hn : ∀ p, 0 ≤ f p) (x : ℝ) : 0 ≤ marginal f x :=
  integral_nonneg fun _ => hn _

theorem line_sq (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) (hn : ∀ p, 0 ≤ f p)
    (x : ℝ) :
    2*(∫ y, f (x,y)^2) ≤ marginal f x * (∫ y, |(fderiv ℝ f (x,y)) (0,1)|) := by
  have hd : ContDiff ℝ 1 (fun y => f (x,y)) := hf.comp (contDiff_const.prodMk contDiff_id)
  have h := vertical hd (section_compact hs x) (fun _ => hn _)
  rw [show deriv (fun y => f (x,y)) = fun y => (fderiv ℝ f (x,y)) (0,1)
    from funext fun y => (vertical_deriv hf x y).deriv] at h
  exact h

theorem line_estimate (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) (hn : ∀ p, 0 ≤ f p)
    {G : ℝ} (hp : 0 < G) (x : ℝ) (hx : marginal f x ≤ G) :
    |deriv (height G (marginal f)) x| + 2*(∫ y, f (x,y)^2) ≤ G*(∫ y, slope f (x,y)) := by
  have ha := marginal_nn hn x
  have hd : ContDiff ℝ 1 (marginal f) := marginal_contDiff hf hs
  rw [height_deriv hd hp,show deriv (marginal f) x = _ from marginal_deriv hf hs x]
  refine (add_le_add (mul_le_mul_of_nonneg_left abs_integral_le_integral_abs
    (by positivity)) (line_sq hf hs hn x)).trans ?_
  have hu := (section_integrable (partial_continuous hf (1,0)) (partial_compact hs (1,0)) x).abs
  have hv := (section_integrable (partial_continuous hf (0,1)) (partial_compact hs (0,1)) x).abs
  have hw := section_integrable (slope_cont hf) (slope_compact hs) x
  let k := G*√(1-(marginal f x/G)^2)
  rw [← integral_const_mul,← integral_const_mul,← integral_add (hu.const_mul k)
    (hv.const_mul (marginal f x)),← integral_const_mul]
  exact integral_mono ((hu.const_mul k).add (hv.const_mul _)) (hw.const_mul G)
    (fun _ => weight_bound ha hp hx _ _)

theorem sobolev (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) (hn : ∀ p, 0 ≤ f p) :
    4*π*(∫ p, f p^2) ≤ (∫ p, slope f p)^2 := by
  have hi : Integrable (fun p => f p^2) (volume.prod volume) := by
    simp only [sq]
    exact (hf.continuous.mul hf.continuous).integrable_of_hasCompactSupport hs.mul_right
  have hj : Integrable (slope f) (volume.prod volume) :=
    (slope_cont hf).integrable_of_hasCompactSupport (slope_compact hs)
  rw [Measure.volume_eq_prod,integral_prod _ hi,integral_prod _ hj]
  have hg : ContDiff ℝ 1 (marginal f) := marginal_contDiff hf hs
  have hc : HasCompactSupport (marginal f) := marginal_compact hs
  obtain ⟨z,hz⟩ := peak hg.continuous hc (marginal_nn hn)
  let G := marginal f z
  rcases (marginal_nn hn z).eq_or_lt with h|hp
  · have hz' (x : ℝ) : marginal f x = 0 := le_antisymm ((hz x).trans_eq h.symm) (marginal_nn hn x)
    have hn' (x : ℝ) : (∫ y, f (x,y)^2) ≤ 0 := by
      have hl := line_sq hf hs hn x
      rw [hz',zero_mul] at hl
      linarith
    exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (integral_nonpos hn')).trans (sq_nonneg _)
  have hv := twice_le_variation (height_c1 hg G) (height_compact hc G) z
  have he : height G (marginal f) z = G^2*(π/4) := by
    unfold height
    rw [show marginal f z/G = 1 from div_self hp.ne',arc_one]
  rw [he] at hv
  have hd : Integrable (fun x => |deriv (height G (marginal f)) x|) :=
    ((contDiff_one_iff_deriv.mp (height_c1 hg G)).2.integrable_of_hasCompactSupport
      (height_compact hc G).deriv).abs
  have ht := integral_mono (hd.add (hi.integral_prod_left.const_mul 2))
    (hj.integral_prod_left.const_mul G) (fun x => line_estimate hf hs hn hp x (hz x))
  rw [integral_add' hd (hi.integral_prod_left.const_mul 2),integral_const_mul,integral_const_mul] at ht
  linarith only [mul_le_mul_of_nonneg_left ht pi_pos.le, mul_le_mul_of_nonneg_left hv pi_pos.le,
    sq_nonneg ((∫ x, ∫ y, slope f (x,y))-π*G)]

end Strichartz.Slice
