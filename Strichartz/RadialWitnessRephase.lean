module

public import Strichartz.RadialWitnessPair
import all Strichartz.RadialWitnessPair

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! A genuine phase gauge of the full Schmidt decomposition. Opposite
phases in the two factors leave the original three-dimensional input
unchanged and preserve every physical arc density used here. -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Stability.SixProbe.RadialWitness
open ProductL2

theorem tensor_unit_phase (g : PlaneH) (v : LineH) {z : ℂ} (hz : ‖z‖=1) :
    tensor (z • g) (conj z • v)=tensor g v := by
  have hh : z*conj z=1 := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hz]; norm_num
  simp only [←tensorMap_apply,map_smul,LinearMap.smul_apply]
  rw [smul_comm,smul_smul,hh,one_smul]

end Strichartz.Free.Stability.SixProbe.RadialWitness
namespace Strichartz.Free.Decomposition
open Gauss Stability.SixProbe.RadialWitness
variable {F : H} {ι : Type} (d : Decomposition F ι)
local notation "o₁" => (Sum.inl () : Unit ⊕ ι)

/-- Opposite constant phases change only the Schmidt representation. -/
def rephase {z : ℂ} (hz : ‖z‖=1) : Decomposition F ι where
  g i := z • d.g i
  v i := conj z • d.v i
  a := d.a
  unit := d.unit
  plane := ⟨fun i => by rw [norm_smul,hz,d.plane.norm_eq_one,one_mul],
    fun i j hij => by dsimp only; rw [inner_smul_left,inner_smul_right,d.plane.2 hij,mul_zero,mul_zero]⟩
  line := ⟨fun i => by rw [norm_smul,Complex.norm_conj,hz,d.line.norm_eq_one,one_mul],
    fun i j hij => by dsimp only; rw [inner_smul_left,inner_smul_right,d.line.2 hij,mul_zero,mul_zero]⟩
  positive := d.positive
  leading := d.leading
  mass := d.mass
  expansion := d.expansion.congr_fun fun i => by rw [tensor_unit_phase (d.g i) (d.v i) hz]

theorem rephase_planeHit {z : ℂ} (hz : ‖z‖=1) (p : PlaneH) :
    (d.rephase hz).planeHit p=d.planeHit p := by
  change ‖⟪z • d.g o₁,p⟫_ℂ‖=‖⟪d.g o₁,p⟫_ℂ‖
  rw [inner_smul_left,norm_mul,Complex.norm_conj,hz,one_mul]

theorem rephase_lineHit {z : ℂ} (hz : ‖z‖=1) (p : LineH) :
    (d.rephase hz).lineHit p=d.lineHit p := by
  change ‖⟪conj z • d.v o₁,p⟫_ℂ‖=‖⟪d.v o₁,p⟫_ℂ‖
  rw [inner_smul_left,norm_mul,Complex.norm_conj,Complex.norm_conj,hz,one_mul]

theorem rephase_miss {z : ℂ} (hz : ‖z‖=1) (p : LineH) :
    (d.rephase hz).miss p=d.miss p := by rw [miss,miss,rephase_lineHit]

theorem rephase_bestPlane {a z : ℂ} {p : PlaneH} (hz : ‖z‖=1) (hp : d.BestPlane a p) :
    (d.rephase hz).BestPlane a p := by
  refine ⟨hp.1,?_⟩
  intro b q hq
  have hh := hp.2 hq
  change ‖⟪z • d.g o₁,q⟫_ℂ‖^2≤(d.rephase hz).planeHit p^2
  rw [rephase_planeHit,inner_smul_left,norm_mul,Complex.norm_conj,hz,one_mul]
  exact hh

theorem rephase_bestLine {a z : ℂ} {p : LineH} (hz : ‖z‖=1)
    (hp : d.BestLine a (z • p)) : (d.rephase hz).BestLine a p := by
  have hh : d.lineHit (z • p)=d.lineHit p := by
    rw [lineHit,inner_smul_right,norm_mul,hz,one_mul]
    rfl
  have hn : conj z*z=1 := by rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,hz]; norm_num
  refine ⟨?_,?_,?_⟩
  · have hw := hp.1.unit_phase (by simpa using hz : ‖conj z‖=1)
    simpa only [smul_smul,hn,one_smul] using hw
  · change ⟪conj z • d.v o₁,p⟫_ℂ=↑((d.rephase hz).lineHit p)
    rw [inner_smul_left,starRingEnd_self_apply,←inner_smul_right,hp.2.1,hh,rephase_lineHit]
  · intro b q hq
    rw [rephase_lineHit,rephase_lineHit]
    simpa only [hh] using hp.2.2 hq

end Strichartz.Free.Decomposition
namespace Strichartz.Free.DimFlow
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem phase_norm_ae {z : ℂ} (hz : ‖z‖=1) (t : ℝ) (u : Input E) :
    ∀ᵐ x ∂volume,‖flow t (z • u) x‖=‖flow t u x‖ := by
  have he : flow t (z • u)=z • flow t u := (evolve t).map_smul z u
  rw [he]
  filter_upwards [Lp.coeFn_smul z (flow t u)] with x hx
  rw [hx,Pi.smul_apply,smul_eq_mul,norm_mul,hz,one_mul]

end Strichartz.Free.DimFlow
namespace Strichartz.Free.Decomposition
open Gauss Stability.SixProbe.RadialWitness
variable {F : H} {ι : Type} (d : Decomposition F ι)
local notation "o₁" => (Sum.inl () : Unit ⊕ ι)

theorem rephase_P₄ {z : ℂ} (hz : ‖z‖=1) (t : ℝ) :
    (d.rephase hz).P₄ t=d.P₄ t := by
  rw [P₄_flow,P₄_flow]
  congr 1
  apply integral_congr_ae
  filter_upwards [DimFlow.phase_norm_ae hz t (d.g o₁)] with x hx
  change ‖DimFlow.flow t (z • d.g o₁) x‖^4=‖DimFlow.flow t (d.g o₁) x‖^4
  rw [hx]

theorem rephase_P₆ {z : ℂ} (hz : ‖z‖=1) (t : ℝ) :
    (d.rephase hz).P₆ t=d.P₆ t := by
  rw [P₆_flow,P₆_flow]
  congr 1
  apply integral_congr_ae
  filter_upwards [DimFlow.phase_norm_ae (by simpa using hz : ‖conj z‖=1) t (d.v o₁)] with x hx
  change ‖DimFlow.flow t (conj z • d.v o₁) x‖^6=‖DimFlow.flow t (d.v o₁) x‖^6
  rw [hx]

theorem rephase_lineCube_slice {z : ℂ} (hz : ‖z‖=1) (t : ℝ) :
    Extract.slice (d.rephase hz).lineCube t/Lens.constant=Extract.slice d.lineCube t/Lens.constant := by
  rw [lineCube_slice_flow,lineCube_slice_flow]
  congr 2
  apply integral_congr_ae
  filter_upwards [DimFlow.phase_norm_ae (by simpa using hz : ‖conj z‖=1) t (d.v o₁)] with x hx
  change ‖DimFlow.flow t (conj z • d.v o₁) x‖^(10/3:ℝ)=‖DimFlow.flow t (d.v o₁) x‖^(10/3:ℝ)
  rw [hx]

theorem rephase_arcPlane {z : ℂ} (hz : ‖z‖=1) (c : TwoArcs.Data) (I : Set ℝ) :
    (d.rephase hz).arcPlane c I=d.arcPlane c I := by
  unfold arcPlane
  simp_rw [rephase_P₄]

theorem rephase_arcLine {z : ℂ} (hz : ‖z‖=1) (c : TwoArcs.Data) (I : Set ℝ) :
    (d.rephase hz).arcLine c I=d.arcLine c I := by
  unfold arcLine
  simp_rw [rephase_P₆,rephase_lineCube_slice]

end Strichartz.Free.Decomposition
