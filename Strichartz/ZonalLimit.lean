module

public import Strichartz.ProjectFactorPick
import all Strichartz.ProjectFactorPick
public import Strichartz.ZonalGlobal
import all Strichartz.ZonalGlobal
public import Strichartz.PacketQuadraticLimit
import all Strichartz.PacketQuadraticLimit

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The sharp bound for a Gaussian mixed cubic moment on all of L². -/
noncomputable section
open MeasureTheory Real Filter
open scoped Topology
namespace Strichartz.Free.Gauss
open Lens Variational

theorem kernel_third_sq (S : Finset R3) (d : R3 → ℂ) :
    kernelThird S d ^ 2 ≤ constant^2 * (kernelGram S d)^3 := by
  refine le_of_tendsto_of_tendsto' ((PolynomialTest.cubic_limit S d).pow 2)
    (((PolynomialTest.mass_limit S d).pow 3).const_mul (constant^2)) ?_
  intro N
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (Zonal.cubic_square _ _ N) (sq_nonneg _)

theorem tri_square {g : H} (hg : Gaussian g) (v : H) :
    tri g v ^ 2 ≤ constant^2 * (‖v‖^2)^3 := by
  obtain ⟨a,b,p,q,γ,ha,hγ,he⟩ := hg
  have hw : g = wave ha b p q γ := Lp.ext (he.trans (wave_ae ha b p q γ).symm)
  let S := Submodule.span ℂ (Set.range (fun r => wave ha b p r γ))
  have hd : Dense (S : Set H) := by
    intro x
    change x ∈ S.topologicalClosure
    rw [show S.topologicalClosure = ⊤ from wave_dense ha b p hγ]
    exact Submodule.mem_top
  have hc : IsClosed {u : H | tri g u ^ 2 ≤ constant^2 * (‖u‖^2)^3} :=
    isClosed_le ((continuous_tri g).pow 2) (by fun_prop)
  refine closure_minimal (s := (S : Set H)) ?_ hc (hd v)
  intro u hu
  obtain ⟨T,d,rfl⟩ := exists_packetSum ha b p q hu
  change tri g _ ^ 2 ≤ _
  rw [hw,tri,packetSum_third ha b p q hγ T d,packetSum_norm ha b p q hγ T d]
  exact kernel_third_sq T d

theorem tri_bound {g : H} (hg : Gaussian g) (v : H) :
    |tri g v| ≤ constant * ‖v‖^3 := by
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg constant_pos.le (by positivity))).mp
  rw [sq_abs,mul_pow,← pow_mul,show 3*2 = 2*3 by decide,pow_mul]
  exact tri_square hg v

theorem tri_attained {g : H} (hg : Gaussian g) : tri g g = constant := by
  have hu := linear_U 1 1 g g
  simp only [one_smul] at hu
  rw [← hg.value_eq]
  unfold tri third J Strichartz.mass
  apply integral_congr_ae
  filter_upwards [hu,hg.nonzero_ae] with p hp hn
  have hv : rel (g+g) g 1 p = 1 := by
    simp only [rel,hp,Complex.real_smul,Complex.ofReal_one,one_mul,add_div,div_self hn,add_sub_cancel_right]
  simp [hv,density]


def cubicField (g v : H) (p : Domain) : ℂ :=
  ((density (U g p)*‖U v p / U g p‖^2 : ℝ) : ℂ) * (U v p / U g p)

theorem rel_add_ae {g : H} (hg : Gaussian g) (v : H) :
    rel (v+g) g 1 =ᵐ[volume] fun p => U v p / U g p := by
  have hu := linear_U 1 1 v g
  simp only [one_smul] at hu
  filter_upwards [hu,hg.nonzero_ae] with p hp hn
  simp only [rel,hp,Complex.real_smul,Complex.ofReal_one,one_mul,add_div,div_self hn,
    add_sub_cancel_right]

theorem cubicField_integrable {g : H} (hg : Gaussian g) (v : H) :
    Integrable (cubicField g v) := by
  have h := weighted_integrable (v+g) g 1 (φ := fun z => ‖z‖^3) (by fun_prop)
    (fun z => by rw [abs_of_nonneg (by positivity : 0 ≤ ‖z‖^3)]; exact le_add_of_nonneg_left zero_le_one)
  have hm := (measurable_U v).div (measurable_U g)
  refine h.mono' ((Complex.continuous_ofReal.comp_aestronglyMeasurable ((finite g).1.mul (hm.norm.pow_const 2).aestronglyMeasurable)).mul
    hm.aestronglyMeasurable) ?_
  filter_upwards [rel_add_ae hg v] with p hp
  change ‖cubicField g v p‖ ≤ _
  have hn : 0 ≤ density (U g p) := by unfold density; positivity
  rw [cubicField,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),hp,
    mul_assoc,← pow_succ]

theorem cubicField_phase {g : H} (hg : Gaussian g) (v : H) {c : ℂ} (hc : ‖c‖ = 1) :
    (c * ∫ p, cubicField g v p).re = tri g (c • v) := by
  erw [← integral_const_mul c (cubicField g v)]
  refine (integral_re ((cubicField_integrable hg v).const_mul c)).symm.trans (integral_congr_ae ?_)
  filter_upwards [U_mul c v,rel_add_ae hg (c • v)] with p hp hq
  change (c * cubicField g v p).re = density (U g p) * (‖rel (c • v + g) g 1 p‖^2 * (rel (c • v + g) g 1 p).re)
  rw [hq,hp,mul_div_assoc,norm_mul,hc,one_mul,cubicField,mul_left_comm,Complex.re_ofReal_mul,
    mul_assoc]

theorem complex_cubic_bound {g : H} (hg : Gaussian g) (v : H) :
    ‖∫ p, cubicField g v p‖ ≤ constant * ‖v‖^3 := by
  obtain ⟨c,hc,he⟩ := Strichartz.Projection.Model.phase (∫ p, cubicField g v p)
  have h := tri_bound hg (c • v)
  rw [← cubicField_phase hg v hc,he,Complex.ofReal_re,abs_of_nonneg (norm_nonneg _),
    norm_smul,hc,one_mul] at h
  exact h

theorem complex_cubic_attained {g : H} (hg : Gaussian g) :
    ‖∫ p, cubicField g g p‖ = constant := by
  have h := complex_cubic_bound hg g
  rw [hg.unit,one_pow,mul_one] at h
  refine le_antisymm h ?_
  have he := cubicField_phase hg g (c := 1) norm_one
  rw [one_mul,one_smul,tri_attained hg] at he
  exact he.symm.trans_le (Complex.re_le_norm _)

end Strichartz.Free.Gauss
