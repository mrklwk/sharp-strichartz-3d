module

public import Strichartz.BasisFrame
import all Strichartz.BasisFrame
public import Strichartz.BasisPenalty
import all Strichartz.BasisPenalty
public import Strichartz.BasisDense
import all Strichartz.BasisDense
public import Strichartz.BasisFatou
import all Strichartz.BasisFatou
public import Strichartz.BasisBottom
import all Strichartz.BasisBottom

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Passage from finite sums to arbitrary data. The coefficients measuring
a departure from stationarity are retained in the inequality throughout
the approximation. They vanish only at the maximizing plane. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace
namespace Strichartz.Free.Gauss.Signed.Coordinates
open Projection.Schur ProductL2 Line.Fock Lens

variable {a : ℂ} {p : PlaneH} {hp : Width a p} (w : Coordinates hp)

def productModes (k : Mode × ℕ) := separatedInput (w.modes k.1) (Basis.h hp.2.1 k.2)

def bound (v : LineH) (G : H) :=
  constant * (R*‖G‖^2 + (Q-R)*‖project p G‖^2 +
    (m+s-Q)*bottomEnergy hp.2.1 p v G + penalty (fun i => project (w.modes i) G) v)

theorem bound_limit {v : LineH} {G : H} {u : ℕ → LineH} {g : ℕ → H}
    (hv : Tendsto u atTop (𝓝 v)) (hG : Tendsto g atTop (𝓝 G)) :
    Tendsto (fun n => w.bound (u n) (g n)) atTop (𝓝 (w.bound v G)) := by
  have h₀ : Tendsto (fun n => project p (g n)) atTop (𝓝 (project p G)) :=
    ((embed p).adjoint.continuous.tendsto G).comp hG
  exact (((((hG.norm.pow 2).const_mul R).add ((h₀.norm.pow 2).const_mul (Q-R))).add
    ((bottom_limit hp.2.1 p hv hG).const_mul (m+s-Q))).add
    (penalty_limit w.modes hv hG)).const_mul constant

def DenseBound :=
  ∀ v : LineH, v ∈ finiteSpan (Basis.h hp.2.1) → ‖v‖ = 1 →
  ∀ G : H, G ∈ finiteSpan w.productModes →
    cost (separatedInput p v) G ≤ w.bound v G

theorem extend (h : w.DenseBound) {v : LineH} (hv : ‖v‖ = 1) (G : H) :
    cost (separatedInput p v) G ≤ w.bound v G := by
  obtain ⟨u,hu,ht⟩ := approx_line hv (Basis.tight hp.2.1)
  obtain ⟨g,hg,hs⟩ := approx_full w.tight (Basis.tight hp.2.1) G
  exact cost_limit (product_limit p ht) hs (w.bound_limit ht hs)
    (fun n => h _ (hu n).1 (hu n).2 _ (hg n))

theorem young_bound {v : LineH} (hv : ‖v‖ = 1) {r : Domain → ℝ} (hr : ∀ z, 0 < r z)
    {G : H} (d : Decomposition (w.frame v) hp.2.1 r G) :
    cost (separatedInput p v) G ≤ w.bound v G := by
  have ht := penalized d hv
  have he : (w.frame v).mode = w.modes := rfl
  rw [he] at ht
  unfold cost bound bottomEnergy
  exact (young hr d.intM d.intB).trans (mul_le_mul_of_nonneg_left ht constant_pos.le)

theorem no_penalty {v : LineH} {F : H} {c : ℝ} (hc : PlaneComponent F a p v c)
    (hb : BestPlane F p v) :
    penalty (fun i => project (w.modes i) (input F p v c)) v = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  simp only [w.stationary hc hb i (special_twice hi),norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero]

end Strichartz.Free.Gauss.Signed.Coordinates
