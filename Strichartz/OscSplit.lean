module

public import Strichartz.OscEntry
import all Strichartz.OscEntry
public import Strichartz.OscExtract
import all Strichartz.OscExtract
public import Strichartz.OscPlane
import all Strichartz.OscPlane
public import Strichartz.OscTrace
import all Strichartz.OscTrace
public import Strichartz.OscMoment
import all Strichartz.OscMoment

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Pairings of the spatial factors after the beam change of coordinates. -/
noncomputable section
open MeasureTheory Real
open scoped ComplexConjugate InnerProductSpace
namespace Strichartz.Free.Gauss.Signed.Coordinates
open Line.Fock.Basis OscTime Projection.Schur Lens
variable {a : ℂ} {p : PlaneH} {hp : Width a p} (w : Coordinates hp)

theorem planar_mode (t : ℝ) (i l j k : ℕ) (s u : Fin 2)
    (hs : ¬(l=0 ∧ s=1)) (hu : ¬(k=0 ∧ u=1)) :
    ⟪w.modes (i,l,s),w.planar t (w.modes (j,k,u))⟫_ℂ =
      if l=k ∧ s=u then conj (ρ a t)^i * ρ a t^j * ↑(V Projection.Schur.q l i j)
      else 0 :=
  w.modes_entry _ (ρ_norm hp.2.1 t)
    (w.polar_extract _ _ _ (w.planar_pulse t)) i l j k s u hs hu

def tracePair (ha : 0 < a.re) (t : ℝ) (k m : ℕ) (s : ℝ) :=
  conj (traceFn ha t k (√2*s)) * traceFn ha t m (√2*s)

theorem trace_gram (ha : 0 < a.re) (t : ℝ) (k m : ℕ) :
    Integrable (tracePair ha t k m) ∧
    (∫ s, tracePair ha t k m s) = if k=m then (↑√2:ℂ)⁻¹ else 0 := by
  let F (s : ℝ) := conj (traceFn ha t k s) * traceFn ha t m s
  have he : (fun s : ℝ => ⟪lineFlow t (h ha k) s,lineFlow t (h ha m) s⟫_ℂ) =ᵐ[volume] F := by
    filter_upwards [traceFn_ae ha t k,traceFn_ae ha t m] with s hk hm
    rw [RCLike.inner_apply',hk,hm]
  have hi : Integrable F := (L2.integrable_inner _ _).congr he
  have h₂ : 0 < √2 := by positivity
  refine ⟨hi.comp_mul_left' h₂.ne',?_⟩
  change (∫ s : ℝ, F (√2*s)) = _
  erw [Measure.integral_comp_mul_left F,← integral_congr_ae he,← L2.inner_def,
    lineFlow_inner,abs_of_pos (inv_pos.mpr h₂),Complex.real_smul,Complex.ofReal_inv]
  split
  next hkm =>
    subst m
    rw [inner_self_eq_norm_sq_to_K,(h ha).orthonormal.1]
    simp
  next hkm => rw [(h ha).orthonormal.2 hkm,mul_zero]

def vector (T : Hermites.Index) (i : ℕ) := w.modes (i,T.2.1,T.2.2.1)

def spacePair (t : ℝ) (T S : Hermites.Index) (i j : ℕ) (z : Lens.Space) :=
  w.planePair t (w.vector T i) (w.vector S j) z.1 *
    tracePair hp.2.1 t T.2.2.2 S.2.2.2 z.2

theorem space_gram (t : ℝ) (T S : Hermites.Index) (i j : ℕ) :
    Integrable (w.spacePair t T S i j) ∧
    (∫ z, w.spacePair t T S i j z) =
      ⟪w.vector T i,w.planar t (w.vector S j)⟫_ℂ *
      (if T.2.2.2=S.2.2.2 then (↑√2:ℂ)⁻¹ else 0) := by
  have hf := w.plane_gram t (w.vector T i) (w.vector S j)
  have hg := trace_gram hp.2.1 t T.2.2.2 S.2.2.2
  rw [Measure.volume_eq_prod]
  refine ⟨hf.1.mul_prod hg.1,?_⟩
  unfold spacePair
  erw [integral_prod_mul _ (tracePair hp.2.1 t T.2.2.2 S.2.2.2),hf.2,hg.2]

end Strichartz.Free.Gauss.Signed.Coordinates
