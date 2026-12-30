module

public import Strichartz.ZonalLimit
import all Strichartz.ZonalLimit
public import Strichartz.ZonalGap
import all Strichartz.ZonalGap
public import Strichartz.ZonalZero
import all Strichartz.ZonalZero

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Quantitative stability and all equality cases for the Gaussian mixed cubic. -/
noncomputable section
open MeasureTheory Real Filter
open scoped Topology InnerProductSpace
namespace Strichartz.Free.Gauss
open Lens Variational

theorem kernel_third_gap (S : Finset R3) (d : R3 → ℂ) :
    kernelThird S d ^ 2 ≤ constant^2 * ((97/100 * kernelGram S d +
      3/100 * PolynomialTest.mass S (PacketCancel.weight d) 0) * kernelGram S d ^ 2) := by
  have h := PolynomialTest.mass_limit S d
  refine le_of_tendsto_of_tendsto' ((PolynomialTest.cubic_limit S d).pow 2)
    ((((h.const_mul (97/100:ℝ)).add_const (3/100 * PolynomialTest.mass S
      (PacketCancel.weight d) 0)).mul (h.pow 2)).const_mul (constant^2)) ?_
  intro N
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (Zonal.cubic_gap_strong _ _ N) (sq_nonneg _)

theorem tri_gap {g : H} (hg : Gaussian g) (v : H) :
    tri g v ^ 2 ≤ constant^2 * ((97/100 * ‖v‖^2 +
      3/100 * ‖⟪g,v⟫_ℂ‖^2) * (‖v‖^2)^2) := by
  obtain ⟨a,b,p,q,γ,ha,hγ,he⟩ := hg
  have hw : g = wave ha b p q γ := Lp.ext (he.trans (wave_ae ha b p q γ).symm)
  let S := Submodule.span ℂ (Set.range (fun r => wave ha b p r γ))
  have hd : Dense (S : Set H) := by
    intro x
    change x ∈ S.topologicalClosure
    rw [show S.topologicalClosure = ⊤ from wave_dense ha b p hγ]
    exact Submodule.mem_top
  have hc : IsClosed {u : H | tri g u ^ 2 ≤ constant^2 * ((97/100 * ‖u‖^2 +
      3/100 * ‖⟪g,u⟫_ℂ‖^2) * (‖u‖^2)^2)} :=
    isClosed_le ((continuous_tri g).pow 2) (by fun_prop)
  refine closure_minimal (s := (S : Set H)) ?_ hc (hd v)
  intro u hu
  obtain ⟨T,d,rfl⟩ := exists_packetSum ha b p q hu
  change tri g _ ^ 2 ≤ _
  rw [hw,tri,packetSum_third ha b p q hγ T d,packetSum_norm ha b p q hγ T d,
    ← packet_zero ha b p q hγ T d]
  exact kernel_third_gap T d

theorem complex_cubic_gap {g : H} (hg : Gaussian g) (v : H) :
    ‖∫ p, cubicField g v p‖^2 ≤ constant^2 * ((97/100 * ‖v‖^2 +
      3/100 * ‖⟪g,v⟫_ℂ‖^2) * (‖v‖^2)^2) := by
  obtain ⟨c,hc,he⟩ := Strichartz.Projection.Model.phase (∫ p, cubicField g v p)
  have h := tri_gap hg (c • v)
  rw [← cubicField_phase hg v hc,he,Complex.ofReal_re,norm_smul,inner_smul_right,norm_mul,
    hc,one_mul,one_mul] at h
  exact h

theorem complex_cubic_scalar {g : H} (hg : Gaussian g) (c : ℂ) :
    ‖∫ p, cubicField g (c • g) p‖ = constant * ‖c • g‖^3 := by
  have he : cubicField g (c • g) =ᵐ[volume]
      fun p => (↑(‖c‖^2:ℝ) * c) * cubicField g g p := by
    filter_upwards [U_mul c g,hg.nonzero_ae] with p hp hn
    simp only [cubicField,hp,mul_div_cancel_right₀ _ hn,div_self hn,norm_one,one_pow,
      mul_one,Complex.ofReal_mul]
    ring
  erw [integral_congr_ae he,integral_const_mul _ (cubicField g g)]
  erw [norm_mul,complex_cubic_attained hg,
    norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),
    norm_smul,hg.unit]
  ring

theorem complex_cubic_eq_iff {g : H} (hg : Gaussian g) (v : H) :
    ‖∫ p, cubicField g v p‖ = constant * ‖v‖^3 ↔ ∃ c : ℂ, v = c • g := by
  constructor
  · intro he
    by_cases hz : v = 0
    · exact ⟨0,by rw [hz,zero_smul]⟩
    have hv := norm_pos_iff.mpr hz
    have h := complex_cubic_gap hg v
    rw [he,mul_pow] at h
    have h' := le_of_mul_le_mul_left h (pow_pos constant_pos 2)
    rw [show (‖v‖^3)^2 = ‖v‖^2*(‖v‖^2)^2 by ring] at h'
    have h'' := le_of_mul_le_mul_right h' (by positivity)
    have hh : ‖⟪g,v⟫_ℂ‖ = ‖g‖ * ‖v‖ := by
      refine le_antisymm (norm_inner_le_norm _ _) ?_
      rw [hg.unit,one_mul]
      apply (sq_le_sq₀ hv.le (norm_nonneg _)).mp
      linarith only [h'']
    have hg₀ : g ≠ 0 := norm_pos_iff.mp (by rw [hg.unit]; norm_num)
    obtain ⟨c,_,hc⟩ := (norm_inner_eq_norm_iff hg₀ hz).mp hh
    exact ⟨c,hc⟩
  · rintro ⟨c,rfl⟩
    exact complex_cubic_scalar hg c

end Strichartz.Free.Gauss
