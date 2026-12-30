module

public import Strichartz.SignPlanePhysical
import all Strichartz.SignPlanePhysical

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-!
# The signed estimate without exact orthogonality

Finite approximants need not be tangent-orthogonal. Keep the four
corresponding squared overlaps in the estimate and let them vanish
only after taking the limit.
-/
noncomputable section
open MeasureTheory Finset Filter
open scoped InnerProductSpace Topology
namespace Strichartz.Free.Gauss.Signed
open Projection.Schur ProductL2

def special : Finset Mode := {(0,1,0),(0,1,1),(1,0,0),(1,0,1)}

theorem special_twice {d : Mode} (hd : d ∈ special) : twice d.1 d.2.1 = 2 := by
  simp only [special,mem_insert,mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl <;> rfl

theorem mem_special {d : Mode} (hd : twice d.1 d.2.1 = 2) : d ∈ special := by
  rcases d with ⟨i,l,r⟩
  change twice i l = 2 at hd
  simp [special]
  unfold twice at hd
  split at hd <;> omega

def penalty (u : Mode → LineH) (v : LineH) :=
  ∑ d ∈ special, (delta d.1 d.2.1 - s*entry y d.2.1 d.1 d.1)*‖⟪u d,v⟫_ℂ‖^2

theorem penalty_limit (e : Mode → PlaneH) {v : LineH} {G : H} {w : ℕ → LineH} {W : ℕ → H}
    (hv : Tendsto w atTop (𝓝 v)) (hG : Tendsto W atTop (𝓝 G)) :
    Tendsto (fun n => penalty (fun i => project (e i) (W n)) (w n)) atTop
      (𝓝 (penalty (fun i => project (e i) G) v)) := by
  unfold penalty
  refine tendsto_finsetSum _ fun i _ => ?_
  have hp : Tendsto (fun n => project (e i) (W n)) atTop (𝓝 (project (e i) G)) :=
    ((embed (e i)).adjoint.continuous.tendsto G).comp hG
  exact ((hp.inner (𝕜 := ℂ) hv).norm.pow 2).const_mul _

private def correction (d : Mode) (u v : LineH) :=
  if d ∈ special then (delta d.1 d.2.1 - s*entry y d.2.1 d.1 d.1)*‖⟪u,v⟫_ℂ‖^2 else 0

private theorem correction_sum (u : Mode → LineH) (v : LineH) :
    HasSum (fun d => correction d (u d) v) (penalty u v) := by
  have h : ∑ d ∈ special, correction d (u d) v = penalty u v :=
    sum_congr rfl (fun d hd => if_pos hd)
  rw [← h]
  exact hasSum_sum_of_ne_finset_zero (fun d hd => if_neg hd)

theorem evenPart_exact (u : LineH) {v : LineH} (hv : ‖v‖ = 1) :
    2*‖evenPart u v‖^2 = ‖u‖^2 + ‖⟪u,v⟫_ℂ‖^2 := by
  rw [evenPart,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),
    mul_pow,norm_add_sq (𝕜 := ℂ),inner_tensor,← inner_conj_symm v u,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,norm_tensor,norm_tensor,hv]
  change 2*((1/2:ℝ)^2*((‖u‖*1)^2+2*‖⟪u,v⟫_ℂ‖^2+(1*‖u‖)^2)) = _
  ring

private theorem corrected (d : Mode) (u : LineH) {v : LineH} (hv : ‖v‖ = 1) :
    charge d.1 d.2.1 * ‖evenPart u v‖^2 ≤
      (delta d.1 d.2.1 - s*entry y d.2.1 d.1 d.1)*‖u‖^2 + correction d u v := by
  by_cases h : d ∈ special
  · rw [charge,special_twice h,Nat.cast_ofNat,mul_comm (2:ℝ),mul_assoc,
      evenPart_exact u hv,correction,if_pos h,mul_add]
  · rw [correction,if_neg h,add_zero]
    exact evenPart_bound hv (fun he => (h (mem_special he)).elim)

variable {p : PlaneH} {v : LineH} {a : ℂ} {ha : 0 < a.re} {r : Domain → ℝ} {G : H}
    {e : Frame p v}

private theorem ground_sum (e : Frame p v) (G : H) :
    HasSum (fun d => groundW d * ‖project (e.mode d) G‖^2) (‖project p G‖^2) := by
  refine (hasSum_ite_eq ((0,0,0) : Mode) _).congr_fun ?_
  rintro ⟨i,l,t⟩
  by_cases h : 2*i+l = 0
  · have hi : i = 0 := by omega
    have hl : l = 0 := by omega
    subst i l
    have ht : t = 0 ∨ t = 1 := by omega
    rcases ht with rfl|rfl <;> simp [groundW,e.head,e.vacant,project_zero]
  · have he : ((0,0,0):Mode) ≠ (i,l,t) := by
      simp
      omega
    simp only [groundW,h,if_false,Ne.symm he,zero_mul]

private theorem finite_pay (d : Decomposition e ha r G) (hv : ‖v‖ = 1) (T : Finset d.ι) :
    ∑ i ∈ T, (d.block i).pay ≤
      R*‖G‖^2 + (Q-R)*‖project p G‖^2 - s*(∫ z, B r (Free.U G) z) +
      penalty (fun i => project (e.mode i) G) v := by
  have H := hasSum_sum (s := T) fun i _ => (d.block i).pay_sum
  refine hasSum_le ?_ H ((((e.tight G).mul_left R).add
    ((ground_sum e G).mul_left (Q-R))).sub (d.diagonal.mul_left s) |>.add
      (correction_sum (fun i => project (e.mode i) G) v))
  intro j
  simp only [← mul_sum,Planar.diagonal_eq]
  have h := (d.difference j).summable.sum_le_tsum T (fun i _ => (d.block i).slot_nonneg j)
  rw [(d.difference j).tsum_eq] at h
  refine ((mul_le_mul_of_nonneg_left h (charge_pos j.1 j.2.1).le).trans
    (corrected j _ hv)).trans_eq ?_
  rw [delta_eq]
  ring

theorem penalized (d : Decomposition e ha r G) (hv : ‖v‖ = 1) :
    m*(∫ z, M r (Free.U (separatedInput p v)) (Free.U G) z) +
      s*(∫ z, B r (Free.U G) z) ≤
    R*‖G‖^2 + (Q-R)*‖project p G‖^2 +
      (m+s-Q)*‖Row.B (Line.Fock.beam (tensor (project p G) v))
        (Line.Fock.unitPacket ha 0)‖^2 + penalty (fun i => project (e.mode i) G) v := by
  have h : m*(∫ z, M r (Free.U (separatedInput p v)) (Free.U G) z) -
      (m+s-Q)*‖Row.B (Line.Fock.beam (tensor (project p G) v))
        (Line.Fock.unitPacket ha 0)‖^2 ≤
      R*‖G‖^2 + (Q-R)*‖project p G‖^2 - s*(∫ z, B r (Free.U G) z) +
        penalty (fun i => project (e.mode i) G) v := by
    refine le_of_tendsto ((d.weighted.mul_left m).sub (d.base.mul_left (m+s-Q))) ?_
    exact Filter.Eventually.of_forall fun T =>
      (sum_le_sum (fun i _ => Planar.radial_bound (d.block i))).trans (finite_pay d hv T)
  linarith only [h]

end Strichartz.Free.Gauss.Signed
