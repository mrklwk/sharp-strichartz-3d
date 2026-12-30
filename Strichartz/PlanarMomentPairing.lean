module

public import Strichartz.MomentumIdentities
import all Strichartz.MomentumIdentities

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The full complex pairing of two planar products sharing one factor,
for arbitrary L² inputs. All spacetime integrability is included. -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free
open Lens ProductL2
set_option maxHeartbeats 1000000

def pairTensorRight (g : PlaneH) : PlaneH →ₗ[ℂ] PairH where
  toFun := tensor g
  map_add' p q := by
    apply Lp.ext
    filter_upwards [tensor_ae g (p+q),tensor_ae g p,tensor_ae g q,
      Lp.coeFn_add (tensor g p) (tensor g q),
      Measure.quasiMeasurePreserving_snd.ae (Lp.coeFn_add p q)] with z h hp hq ha hb
    simp only [h,ha,Pi.add_apply,hp,hq,hb,mul_add]
  map_smul' c p := by
    apply Lp.ext
    filter_upwards [tensor_ae g (c • p),tensor_ae g p,Lp.coeFn_smul c (tensor g p),
      Measure.quasiMeasurePreserving_snd.ae (Lp.coeFn_smul c p)] with z h hp ha hb
    simp only [h,ha,hp,hb,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    ring

def pairProjectionRight (P : Set PlaneH) (g : PlaneH) : PlaneH →ₗ[ℂ] PairH :=
  (projectOn (pairSet P)).toLinearMap.comp (pairTensorRight g)

theorem pairProjectionRight_apply (P : Set PlaneH) (g p : PlaneH) :
    pairProjectionRight P g p=pairProj P g p := rfl

theorem pairOsc_memLp {P : Set PlaneH} (hP : PlaneProjection P) (g p : PlaneH) :
    MemLp (pairOsc g p) 2 (angle.prod volume) := by
  apply (memLp_two_iff_integrable_sq_norm (measurable_pairOsc g p).aestronglyMeasurable).mpr
  rw [pairOsc_sq]
  exact (hP g p).1

def pairMoment {P : Set PlaneH} (hP : PlaneProjection P) (g p : PlaneH) :
    Lp ℂ 2 (angle.prod (volume : Measure Plane)) :=
  (pairOsc_memLp hP g p).toLp (pairOsc g p)

theorem pairMoment_ae {P : Set PlaneH} (hP : PlaneProjection P) (g p : PlaneH) :
    ⇑(pairMoment hP g p)=ᵐ[angle.prod volume] pairOsc g p :=
  (pairOsc_memLp hP g p).coeFn_toLp

theorem pairMoment_add {P : Set PlaneH} (hP : PlaneProjection P) (g p q : PlaneH) :
    pairMoment hP g (p+q)=pairMoment hP g p+pairMoment hP g q := by
  obtain ⟨T,hT⟩ := planeOsc_L2
  have ho : (fun z : ℝ × Plane => planeOsc (p+q) z.1 z.2)=ᵐ[angle.prod volume]
      fun z => planeOsc p z.1 z.2+planeOsc q z.1 z.2 := by
    filter_upwards [hT (p+q),hT p,hT q,Lp.coeFn_add (T p) (T q)] with z h hp hq ha
    rw [← h,map_add,ha,Pi.add_apply,hp,hq]
  apply Lp.ext
  filter_upwards [pairMoment_ae hP g (p+q),pairMoment_ae hP g p,pairMoment_ae hP g q,
    Lp.coeFn_add (pairMoment hP g p) (pairMoment hP g q),ho] with z h hp hq ha ho
  simp only [h,ha,Pi.add_apply,hp,hq,pairOsc,ho,mul_add]

theorem pairMoment_smul {P : Set PlaneH} (hP : PlaneProjection P) (g p : PlaneH) (c : ℂ) :
    pairMoment hP g (c • p)=c • pairMoment hP g p := by
  obtain ⟨T,hT⟩ := planeOsc_L2
  have ho : (fun z : ℝ × Plane => planeOsc (c • p) z.1 z.2)=ᵐ[angle.prod volume]
      fun z => c*planeOsc p z.1 z.2 := by
    filter_upwards [hT (c • p),hT p,Lp.coeFn_smul c (T p)] with z h hp ha
    rw [← h,map_smul,ha,Pi.smul_apply,hp,smul_eq_mul]
  apply Lp.ext
  filter_upwards [pairMoment_ae hP g (c • p),pairMoment_ae hP g p,
    Lp.coeFn_smul c (pairMoment hP g p),ho] with z h hp ha ho
  simp only [h,ha,Pi.smul_apply,hp,pairOsc,ho,smul_eq_mul]
  ring

def pairMomentRight {P : Set PlaneH} (hP : PlaneProjection P) (g : PlaneH) :
    PlaneH →ₗ[ℂ] Lp ℂ 2 (angle.prod (volume : Measure Plane)) where
  toFun := pairMoment hP g
  map_add' := pairMoment_add hP g
  map_smul' := fun c p => pairMoment_smul hP g p c

theorem pairMoment_norm {P : Set PlaneH} (hP : PlaneProjection P) (g p : PlaneH) :
    ‖pairMoment hP g p‖=‖pairProj P g p‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  calc
    ‖pairMoment hP g p‖^2=∫ z, ‖pairMoment hP g p z‖^2 ∂angle.prod volume := by
      rw [← real_inner_self_eq_norm_sq,L2.inner_def]
      simp only [real_inner_self_eq_norm_sq]
    _ = ∫ z, ‖pairOsc g p z‖^2 ∂angle.prod volume := by
      apply integral_congr_ae
      filter_upwards [pairMoment_ae hP g p] with z hz
      rw [hz]
    _ = ‖pairProj P g p‖^2 := by rw [pairOsc_sq]; exact (hP g p).2

theorem pairMoment_inner {P : Set PlaneH} (hP : PlaneProjection P) (g p q : PlaneH) :
    ⟪pairMoment hP g p,pairMoment hP g q⟫_ℂ=
      ⟪pairProj P g p,pairProj P g q⟫_ℂ := by
  let T := pairMomentRight hP g
  let R := pairProjectionRight P g
  have hn (p : PlaneH) : ‖T p‖=‖R p‖ := pairMoment_norm hP g p
  change ⟪T p,T q⟫_ℂ=⟪R p,R q⟫_ℂ
  simp only [inner_eq_sum_norm_sq_div_four,← map_add,← map_sub,← map_smul,hn]

theorem planar_pairing {P : Set PlaneH} (hP : PlaneProjection P) (g p q : PlaneH) :
    Integrable (fun z => conj (pairOsc g p z)*pairOsc g q z) (angle.prod volume) ∧
      (∫ z, conj (pairOsc g p z)*pairOsc g q z ∂angle.prod volume)=
        ⟪pairProj P g p,pairProj P g q⟫_ℂ := by
  have he : (fun z => ⟪pairMoment hP g p z,pairMoment hP g q z⟫_ℂ)=ᵐ[angle.prod volume]
      fun z => conj (pairOsc g p z)*pairOsc g q z := by
    filter_upwards [pairMoment_ae hP g p,pairMoment_ae hP g q] with z hp hq
    rw [hp,hq,RCLike.inner_apply']
  refine ⟨(L2.integrable_inner (𝕜:=ℂ) (pairMoment hP g p) (pairMoment hP g q)).congr he,?_⟩
  rw [← integral_congr_ae he]
  have h := pairMoment_inner hP g p q
  rw [L2.inner_def] at h
  exact h

end Strichartz.Free
