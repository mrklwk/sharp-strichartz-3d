module

public import Strichartz.PlanarCrossTerm
import all Strichartz.PlanarCrossTerm
public import Strichartz.SmoothFreeMoments
import all Strichartz.SmoothFreeMoments
public import Strichartz.LeaderOrth
import all Strichartz.LeaderOrth

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Exact planar moments for the free evolution, with their complex
pairing and spacetime integrability. -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free
open Lens ProductL2
set_option maxHeartbeats 1200000

private theorem period_shift {θ : ℝ} (ht : θ ∈ window) : θ+π ∉ window := by
  intro h
  linarith [ht.1,h.2]

theorem free_planar_fourth (p q : PlaneH) :
    Integrable (fun z => 4*‖planeRep p z‖^2*‖planeRep q z‖^2) ∧
      (∫ z, 4*‖planeRep p z‖^2*‖planeRep q z‖^2)=
        ‖pairProj (Collision.generators Plane₂) p q‖^2 := by
  letI : Measure.IsAddHaarMeasure (volume : Measure Plane) := by
    unfold Plane
    rw [Measure.volume_eq_prod]
    exact Measure.prod.instIsAddHaarMeasure _ _
  have hm : Measurable (fourthField p q) := by
    rw [← pairOsc_sq]
    exact (measurable_pairOsc p q).norm.pow_const (2:ℕ)
  have hi := (plane_projection p q).1
  let u := fun z => 4*‖planeRep p z‖^2 * ‖planeRep q z‖^2
  have hu : Measurable u :=
    (measurable_const.mul ((planeRep_measurable p).norm.pow_const (2:ℕ))).mul
      ((planeRep_measurable q).norm.pow_const (2:ℕ))
  have how (θ : ℝ) (ht : θ ∈ window) (x : Plane) :
      fourthField p q (θ,x) = ((cos θ)⁻¹)^(Module.finrank ℝ Plane+2) *
        (π/2 * u (time θ,(cos θ)⁻¹ • x)) := by
    have hd : Module.finrank ℝ Plane + 2 = 4 := by simp [Plane,Module.finrank_prod]
    simp only [u,fourthField,Strichartz.Space.plane,planeOsc,if_pos ht,planeFirst,norm_mul,
      Complex.norm_exp_ofReal_mul_I,one_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,
      sq_abs,hd]
    ring
  have hor (θ : ℝ) (ht : θ ∈ window) (x : Plane) :
      fourthField p q (θ+π,x) = fourthField p q (θ,-x) := by
    simp only [fourthField,Strichartz.Space.plane,planeOsc,if_neg (period_shift ht),
      if_pos ht,add_sub_cancel_right]
  obtain ⟨hiu,he⟩ := Polar.angular_inverse (show 0 < π/2 by positivity) hu hm hi how hor
  rw [show π/(2*(π/2)) = 1 by field_simp,one_mul] at he
  exact ⟨hiu,he.trans (plane_projection p q).2⟩

theorem planeRep_add (p q : PlaneH) :
    planeRep (p+q)=ᵐ[volume] fun z => planeRep p z+planeRep q z := by
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (planeRep_measurable _)
    ((planeRep_measurable p).add (planeRep_measurable q)))).mpr
  apply Filter.Eventually.of_forall
  intro t
  filter_upwards [Center.freePlaneIso_ae t (p+q),Center.freePlaneIso_ae t p,
    Center.freePlaneIso_ae t q,Lp.coeFn_add (Center.freePlaneIso t p)
      (Center.freePlaneIso t q)] with x h hp hq ha
  rw [← h,map_add,ha,Pi.add_apply,hp,hq]
  rfl

theorem planeRep_smul (c : ℂ) (p : PlaneH) :
    planeRep (c • p)=ᵐ[volume] fun z => c*planeRep p z := by
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (planeRep_measurable _)
    (measurable_const.mul (planeRep_measurable p)))).mpr
  apply Filter.Eventually.of_forall
  intro t
  filter_upwards [Center.freePlaneIso_ae t (c • p),Center.freePlaneIso_ae t p,
    Lp.coeFn_smul c (Center.freePlaneIso t p)] with x h hp ha
  rw [← h,map_smul,ha,Pi.smul_apply,hp,smul_eq_mul]
  rfl

def freePair (g p : PlaneH) (z : ℝ × Plane) : ℂ := 2*planeRep g z*planeRep p z

theorem freePair_sq (g p : PlaneH) (z : ℝ × Plane) :
    ‖freePair g p z‖^2=4*‖planeRep g z‖^2*‖planeRep p z‖^2 := by
  simp only [freePair,norm_mul,mul_pow]
  norm_num

theorem freePair_measurable (g p : PlaneH) : Measurable (freePair g p) :=
  (measurable_const.mul (planeRep_measurable g)).mul (planeRep_measurable p)

theorem freePair_memLp (g p : PlaneH) : MemLp (freePair g p) 2 volume := by
  apply (memLp_two_iff_integrable_sq_norm (freePair_measurable g p).aestronglyMeasurable).mpr
  simpa only [freePair_sq] using (free_planar_fourth g p).1

def freePairMoment (g p : PlaneH) : Lp ℂ 2 (volume : Measure (ℝ × Plane)) :=
  (freePair_memLp g p).toLp (freePair g p)

theorem freePairMoment_ae (g p : PlaneH) :
    ⇑(freePairMoment g p)=ᵐ[volume] freePair g p := (freePair_memLp g p).coeFn_toLp

theorem freePairMoment_add (g p q : PlaneH) :
    freePairMoment g (p+q)=freePairMoment g p+freePairMoment g q := by
  apply Lp.ext
  filter_upwards [freePairMoment_ae g (p+q),freePairMoment_ae g p,freePairMoment_ae g q,
    Lp.coeFn_add (freePairMoment g p) (freePairMoment g q),planeRep_add p q]
    with z h hp hq ha ho
  simp only [h,ha,Pi.add_apply,hp,hq,freePair,ho,mul_add]

theorem freePairMoment_smul (g p : PlaneH) (c : ℂ) :
    freePairMoment g (c • p)=c • freePairMoment g p := by
  apply Lp.ext
  filter_upwards [freePairMoment_ae g (c • p),freePairMoment_ae g p,
    Lp.coeFn_smul c (freePairMoment g p),planeRep_smul c p] with z h hp ha ho
  simp only [h,ha,Pi.smul_apply,hp,freePair,ho,smul_eq_mul]
  ring

def freePairMomentRight (g : PlaneH) :
    PlaneH →ₗ[ℂ] Lp ℂ 2 (volume : Measure (ℝ × Plane)) where
  toFun := freePairMoment g
  map_add' := freePairMoment_add g
  map_smul' := fun c p => freePairMoment_smul g p c

theorem freePairMoment_norm (g p : PlaneH) :
    ‖freePairMoment g p‖=‖pairProj (Collision.generators Plane₂) g p‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  calc
    ‖freePairMoment g p‖^2=∫ z, ‖freePairMoment g p z‖^2 := by
      rw [← real_inner_self_eq_norm_sq,L2.inner_def]
      simp only [real_inner_self_eq_norm_sq]
    _ = ∫ z, ‖freePair g p z‖^2 := by
      apply integral_congr_ae
      filter_upwards [freePairMoment_ae g p] with z hz
      rw [hz]
    _ = ‖pairProj (Collision.generators Plane₂) g p‖^2 := by
      simpa only [freePair_sq] using (free_planar_fourth g p).2

theorem freePairMoment_inner (g p q : PlaneH) :
    ⟪freePairMoment g p,freePairMoment g q⟫_ℂ=
      ⟪pairProj (Collision.generators Plane₂) g p,
        pairProj (Collision.generators Plane₂) g q⟫_ℂ := by
  let T := freePairMomentRight g
  let R := pairProjectionRight (Collision.generators Plane₂) g
  have hn (p : PlaneH) : ‖T p‖=‖R p‖ := freePairMoment_norm g p
  change ⟪T p,T q⟫_ℂ=⟪R p,R q⟫_ℂ
  simp only [inner_eq_sum_norm_sq_div_four,← map_add,← map_sub,← map_smul,hn]

def freePlanarPair (g p q : PlaneH) (z : ℝ × Plane) : ℂ :=
  (4*‖planeRep g z‖^2:ℝ)*conj (planeRep p z)*planeRep q z

theorem freePlanarPair_eq (g p q : PlaneH) (z : ℝ × Plane) :
    conj (freePair g p z)*freePair g q z=freePlanarPair g p q z := by
  unfold freePair freePlanarPair
  simp only [map_mul,Complex.ofReal_mul,
    ← Complex.normSq_eq_norm_sq,Complex.normSq_eq_conj_mul_self]
  norm_num only [map_ofNat,Complex.ofReal_ofNat]
  ring

theorem free_planar_pairing (g p q : PlaneH) :
    Integrable (freePlanarPair g p q) ∧
      (∫ z, freePlanarPair g p q z)=
        ⟪pairProj (Collision.generators Plane₂) g p,
          pairProj (Collision.generators Plane₂) g q⟫_ℂ := by
  have he : (fun z => ⟪freePairMoment g p z,freePairMoment g q z⟫_ℂ)=ᵐ[volume]
      freePlanarPair g p q := by
    filter_upwards [freePairMoment_ae g p,freePairMoment_ae g q] with z hp hq
    rw [hp,hq,RCLike.inner_apply',freePlanarPair_eq]
  refine ⟨(L2.integrable_inner (𝕜:=ℂ) (freePairMoment g p) (freePairMoment g q)).congr he,?_⟩
  rw [← integral_congr_ae he]
  have h := freePairMoment_inner g p q
  rw [L2.inner_def] at h
  exact h

theorem free_planar_orthogonal_half {g p : PlaneH} (hg : ‖g‖=1) (hp : ⟪g,p⟫_ℂ=0) :
    (∫ z, 4*‖planeRep g z‖^2*‖planeRep p z‖^2) ≤ ‖p‖^2/2 := by
  rw [(free_planar_fourth g p).2]
  exact pair_projected_half _ hg hp

theorem free_planar_cross_deficit {g p : PlaneH} (hg : ‖g‖=1) (hp : ⟪g,p⟫_ℂ=0) :
    ‖∫ z, freePlanarPair g g p z‖^2 ≤
      Stability.D g*(‖p‖^2/2-∫ z, 4*‖planeRep g z‖^2*‖planeRep p z‖^2) := by
  rw [(free_planar_pairing g g p).2,Stability.deficit hg,(free_planar_fourth g p).2]
  exact pair_projected_cross _ hg hp

end Strichartz.Free
