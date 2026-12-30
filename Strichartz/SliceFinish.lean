module

public import Strichartz.LineFockFinish
import all Strichartz.LineFockFinish
public import Strichartz.SliceEstimate
import all Strichartz.SliceEstimate
public import Strichartz.RatOverlap
import all Strichartz.RatOverlap

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The coherent projection bound now has no geometric hypotheses. -/
noncomputable section
open MeasureTheory Real Filter
open scoped InnerProductSpace Topology ENNReal
namespace Strichartz.Free.Gauss
open Lens Variational SmoothMax Projection Projection.Model

namespace Line.Fock

theorem concentration : Concentration := concentration_of_flux (fun _ h => h.level_estimates)

variable {a : ℂ} {p : PlaneH} {v : LineH}

theorem vacuum_bound (ha : 0 < a.re) (hv : ‖v‖ = 1) (hh : SmallLine a v) :
    ‖vacuum ha v‖^2 < 468/1000 := concentration.vacuum_lt ha hv hh

theorem plane_bound (hp : Width a p) (hv : ‖v‖ = 1) (hh : SmallLine a v) :
    J (separatedInput p v) ≤ (834/1000)*constant := by
  have he := product_affine hp (unit_width hp.2.1 0) hv
  exact he.trans (mul_le_mul_of_nonneg_right (by
    linarith only [concentration.fourth_lt hp.2.1 hv hh]) constant_pos.le)

theorem tested_le (ha : 0 < a.re) (hv : ‖v‖ = 1) {m : ℝ} (hm : 0 ≤ m)
    (ht : ∀ q : LineH, Width a q → ‖⟪v,q⟫_ℂ‖^2 ≤ m) :
    tested v (unitPacket ha 0) ≤ 1/2 + m := by
  let f := overlap (transform a v)
  have hb : 0 < b := by norm_num [b]
  have he : (∫ z, f z ∂area) = 1/b := unit_mass ha hv
  have hi : Integrable f area := by
    by_contra h
    rw [integral_undef h] at he
    exact (div_pos one_pos hb).ne he
  have hq : (∫ z, (f z)^2 ∂area) ≤ (m/b)*(1/b) := by
    by_cases h : Integrable (fun z => (f z)^2) area
    · rw [← he,← integral_const_mul]
      refine integral_mono h (hi.const_mul _) (fun z => ?_)
      have hd : f z ≤ m/b := (le_div_iff₀ hb).mpr (by
        rw [mul_comm,show b*f z = _ from coherent ha v z]
        exact ht _ (unit_width ha z))
      exact (sq (f z)).trans_le (mul_le_mul_of_nonneg_right hd (overlap_pos _ _))
    · rw [integral_undef h]
      positivity
  refine (moment_formula ha v).trans ?_
  rw [hv,one_pow]
  change (1 + 2*b^2*(∫ z, (f z)^2 ∂area))/2 ≤ _
  have hu := mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ 2*b^2)
  rw [show 2*b^2*(m/b*(1/b)) = 2*m by field_simp] at hu
  linarith

end Line.Fock

variable {F : H} {a : ℂ} {p : PlaneH} {v : LineH} {c : ℝ}

theorem PlaneComponent.scaled (h : PlaneComponent F a p v c) :
    c^2 * ‖⟪F,separatedInput p v⟫_ℂ‖^2 = 1 := by
  have hc := zero_le_one.trans h.lower
  have he := congrArg (fun z : ℂ => ‖z‖^2) (h.tests v)
  rw [inner_self_eq_norm_sq_to_K,h.line] at he
  norm_num [norm_mul,Complex.norm_real,mul_pow,abs_of_nonneg hc] at he
  exact he

theorem PlaneComponent.force (h : PlaneComponent F a p v c) (hf : ‖F‖ = 1)
    (hd : value J - J F ≤ value J/10^14)
    {t m : ℝ} (ht : 0 < t) (hm : 0 ≤ m) (hs : t^2*c^2 ≤ 1)
    (hu : 3*(278/1000 + 278/367*(1/2+m)) < 10*t-7-1/100000) :
    ∃ q : LineH, Width a q ∧ m < ‖⟪v,q⟫_ℂ‖^2 := by
  by_contra! hn
  have hb := Line.Fock.tested_le h.plane.2.1 h.line hm hn
  have hc := zero_lt_one.trans_le h.lower
  have hi : t ≤ ⟪F,separatedInput p v⟫_ℝ := by
    apply le_of_mul_le_mul_left _ hc
    rw [h.pair]
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rwa [mul_pow,one_pow,mul_comm]
  have hg := (Line.product_affine h.plane (Line.Fock.unit_width h.plane.2.1 0) h.line).trans
    (mul_le_mul (by linarith only [hb] :
      278/1000+278/367*Line.tested v (Line.Fock.unitPacket h.plane.2.1 0) ≤
      278/1000+278/367*(1/2+m)) gaussian_le_value constant_pos.le (by positivity))
  have hk := law.value_pos
  have he := euler_deficit hf (separatedInput p v)
  rw [h.unit,one_pow,mul_one] at he
  have he' : value J*⟪F,separatedInput p v⟫_ℝ - pairing F (separatedInput p v) ≤
      value J/10^6 := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [he,mul_le_mul_of_nonneg_left hd hk.le,sq_nonneg (value J)]
  linarith only [he',pairing_bound F (separatedInput p v),law.le_value hf,hg,
    mul_lt_mul_of_pos_right hu hk,mul_le_mul_of_nonneg_left hi hk.le]

theorem PlaneComponent.close_overlap (h : PlaneComponent F a p v c) (hf : ‖F‖ = 1)
    (hd : value J - J F ≤ value J/10^14) (hc : c^2 ≤ 20/19) : SquareOverlap F := by
  obtain ⟨q,hq,ht⟩ := h.force hf hd (t := 487/500) (m := 32/95)
    (by norm_num) (by norm_num) (by linarith only [hc]) (by norm_num)
  refine ⟨_,h.plane.product hq,?_⟩
  have hp := zero_lt_one.trans_le h.lower
  rw [← h.tests,norm_mul,mul_pow,Complex.norm_real,Real.norm_of_nonneg hp.le] at ht
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
  linarith only [hc,ht]

theorem PlaneComponent.short (h : PlaneComponent F a p v c) (hf : ‖F‖ = 1)
    (hd : value J - J F ≤ value J/10^14) (hn : ¬Large F) :
    200/179 < c^2 := by
  by_contra! hc
  obtain ⟨q,hq,ht⟩ := h.force hf hd (t := 473/500) (m := 191/895)
    (by norm_num) (by norm_num) (by linarith only [hc]) (by norm_num)
  refine hn ⟨_,h.plane.product hq,?_⟩
  have hp := zero_lt_one.trans_le h.lower
  rw [← h.tests,norm_mul,mul_pow,Complex.norm_real,Real.norm_of_nonneg hp.le] at ht
  apply lt_of_mul_lt_mul_left _ (sq_nonneg c)
  linarith only [hc,ht]

def PlaneOverlap (F : H) :=
  ∃ (a : ℂ) (p : PlaneH) (v : LineH), Width a p ∧ ‖v‖ = 1 ∧
    19/20 ≤ ‖⟪F,separatedInput p v⟫_ℂ‖^2

theorem PlaneOverlap.square (ho : PlaneOverlap F) (hf : ‖F‖ = 1)
    (hd : value J - J F ≤ value J/10^14) : SquareOverlap F := by
  obtain ⟨a,p,q,hp,hq,h⟩ := ho
  obtain ⟨v,c,hc⟩ := hp.component hf hq (lt_of_lt_of_le (by norm_num) h)
  apply hc.close_overlap hf hd
  linarith only [hc.scaled,mul_le_mul_of_nonneg_left (h.trans (hc.dominates hq)) (sq_nonneg c)]

theorem plane_overlap_sharp (ho : PlaneOverlap F) (hf : ‖F‖ = 1)
    (hd : value J - J F ≤ value J/10^14) :
    J F ≤ constant ∧ (J F = constant ↔ Gaussian F) :=
  square_overlap_sharp hf (ho.square hf hd) hd

theorem optimizer_plane (hf : ‖F‖ = 1) (he : J F = value J)
    (ho : PlaneOverlap F) : Gaussian F ∧
    best = ENNReal.ofReal (((1/2:ℝ)*(3/5:ℝ)^(3/2:ℝ))^(3/10:ℝ)) := by
  have := law.value_pos
  exact optimizer_eight_over_twenty_five hf he (ho.square hf (by rw [he,sub_self]; positivity))

end Strichartz.Free.Gauss
