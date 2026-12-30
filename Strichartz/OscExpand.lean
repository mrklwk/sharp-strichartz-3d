module

public import Strichartz.OscExpandSource
import all Strichartz.OscExpandSource
public import Strichartz.OscExpandIndex
import all Strichartz.OscExpandIndex
public import Strichartz.OscBeam
import all Strichartz.OscBeam
public import Strichartz.OscTrace
import all Strichartz.OscTrace

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The physical mixed product at each time, in a finite expansion indexed
by the same blocks as the signed radial form. Only the center line Hermite
and the planar mode depend on the spatial coordinates. -/
noncomputable section
open MeasureTheory Filter Finset Real
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Gauss.Signed.Coordinates
open Projection.Schur (Mode)
open ProductL2 Line.Fock
open Line.Fock.Basis (traceFn)

variable {a : ℂ} {p : PlaneH} {hp : Width a p} (w : Coordinates hp)
    {N : ℕ} {G : H} {v : LineH}

private def productTerm (v : LineH) (G : H) (t : ℝ) (z : Lens.Space)
    (d : Mode) (k j : ℕ) :=
  planeFlow t (w.modes d) (WithLp.toLp 2 z.1) *
    (beamCoeff hp.2.1 (project (w.modes d) G) v k (2*j) *
      traceFn hp.2.1 t k (√2*z.2) * traceFn hp.2.1 t (2*j) 0)

private theorem productTerm_zero (hv : v ∈ lineSpan hp.2.1 N) (hG : G ∈ w.spaceSpan N)
    (t : ℝ) (z : Lens.Space) (d : Mode) (k j : ℕ) (hz : N < d.1 ∨ N < j) :
    w.productTerm v G t z d k j = 0 := by
  obtain ⟨he,hu⟩ := w.projection_cutoff hG d
  have h : beamCoeff hp.2.1 (project (w.modes d) G) v k (2*j) = 0 := by
    unfold beamCoeff
    rcases hz with h|h
    · rw [he (by omega),← Row.col_apply v (0:LineH),map_zero,map_zero,inner_zero_right]
    · exact inner_eq_zero_symm.mp (Basis.beam_cutoff hp.2.1 hu hv k (2*j) (by omega))
  rw [productTerm,h,zero_mul,zero_mul,mul_zero]

private theorem product_expand (hv : v ∈ lineSpan hp.2.1 N) (hG : G ∈ w.spaceSpan N)
    (t : ℝ) : ∀ᵐ z : Lens.Space ∂volume,
      Free.U G (t,z) * lineFlow t v z.2 =
        ∑ d ∈ modeBox N, ∑ k ∈ range (2*N+1), ∑ j ∈ range (N+1),
          w.productTerm v G t z d k j := by
  have hF (n : ℕ) := And.intro (Basis.traceFn_cont hp.2.1 t n) (Basis.traceFn_ae hp.2.1 t n)
  have hs : ∀ᵐ s : ℝ ∂volume, ∀ d : Mode,
      lineFlow t (project (w.modes d) G) s * lineFlow t v s =
        ∑ k ∈ range (2*N+1), ∑ j ∈ range (N+1),
          beamCoeff hp.2.1 (project (w.modes d) G) v k (2*j) *
            traceFn hp.2.1 t k (√2*s) * traceFn hp.2.1 t (2*j) 0 :=
    ae_all_iff.mpr fun d => beam_diagonal hp.2.1 t hF (Basis.traceFn_odd hp.2.1 t)
      (w.projection_cutoff hG d).2 hv
  have he := w.slice_reconstruct t hG
  rw [Measure.volume_eq_prod] at he ⊢
  filter_upwards [he,Measure.quasiMeasurePreserving_snd.ae hs] with z hz h
  rw [hz,sum_mul]
  refine sum_congr rfl fun d _ => ?_
  rw [mul_assoc,h d]
  simp only [productTerm,mul_sum]

theorem block_coefficient (v : LineH) (G : H) (T : Hermites.Index) (i : ℕ) :
    conj ((w.block v G T).a i) = (-1:ℂ)^(T.1-i) *
      beamCoeff hp.2.1 (project (w.modes (i,T.2.1,T.2.2.1)) G) v T.2.2.2 (2*(T.1-i)) := by
  change conj ((-1:ℂ)^(T.1-i) *
    ⟪beam (tensor (project (w.modes (i,T.2.1,T.2.2.1)) G) v),
      tensor (Basis.h hp.2.1 T.2.2.2) (Basis.h hp.2.1 (2*(T.1-i)))⟫_ℂ) = _
  rw [map_mul,map_pow,map_neg,map_one,inner_conj_symm,beamCoeff]

theorem mixed_expansion (hv : v ∈ lineSpan hp.2.1 N) (hG : G ∈ w.spaceSpan N)
    (t : ℝ) : ∀ᵐ z : Lens.Space ∂volume,
      Free.U G (t,z) * lineFlow t v z.2 =
        ∑ T ∈ blockBox N, ∑ i ∈ range (T.1+1),
          conj ((w.block v G T).a i) * (OscTime.ρ a t)^(T.1-i) *
            ↑√(Projection.Schur.b (T.1-i)) *
            planeFlow t (w.modes (i,T.2.1,T.2.2.1)) (WithLp.toLp 2 z.1) *
            traceFn hp.2.1 t T.2.2.2 (√2*z.2) * traceFn hp.2.1 t 0 0 := by
  filter_upwards [w.product_expand hv hG t] with z hz
  rw [hz,regroup_blocks N _ (w.productTerm_zero hv hG t z)]
  refine sum_congr rfl fun T _ => sum_congr rfl fun i _ => ?_
  rw [productTerm,Basis.traceFn_even,block_coefficient]
  ring

end Strichartz.Free.Gauss.Signed.Coordinates
