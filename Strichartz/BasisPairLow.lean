module

public import Strichartz.BasisPair
import all Strichartz.BasisPair
public import Strichartz.BasisTangentDeriv
import all Strichartz.BasisTangentDeriv

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-!
# Cartesian coordinates for a Gaussian of arbitrary complex width

An arbitrary linear exponential on the plane splits into two packet
parameters. A common quadratic coefficient fixes one shared scale. The
first two Cartesian modes have linear tilts, and the trace of the second
modes has a radial quadratic tilt.
-/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Strichartz.Free.Gauss.Signed
open ProductL2 Line.Fock

def cartesian (C : ℂ) (e f : ℕ → LineH) (k : ℕ × ℕ) : PlaneH :=
  C • Cube.separatedInput (e k.1) (f k.2)

theorem cartesian_tight {C : ℂ} {e f : ℕ → LineH} (hC : ‖C‖ = 1)
    (he : Tight e) (hf : Tight f) : Tight (cartesian C e f) := by
  intro q
  refine (plane_tight he hf q).congr_fun fun k => ?_
  rw [cartesian,inner_smul_right,norm_mul,hC,one_mul]

theorem cartesian_ae (C : ℂ) (e f : ℕ → LineH) (i j : ℕ) :
    ∀ᵐ x : Plane₂ ∂volume, cartesian C e f (i,j) x =
      C * (e i x.ofLp.1 * f j x.ofLp.2) := by
  filter_upwards [Lp.coeFn_smul C (Cube.separatedInput (e i) (f j)),
    Cube.factor_ae (e i) (f j)] with x hx hy
  exact hx.trans (congrArg (C * ·) hy)

def Low (s : ℝ) (u : ℂ) (e : ℕ → LineH) : Prop :=
  ∀ᵐ x : ℝ ∂volume, e 1 x = e 0 x * (↑s * ↑x - u) ∧
    e 2 x = e 0 x * ((↑s * ↑x - u)^2 - 1) / ↑(Real.sqrt 2)

private theorem coords_ae {P Q : ℝ → Prop}
    (hP : ∀ᵐ t : ℝ ∂volume, P t) (hQ : ∀ᵐ t : ℝ ∂volume, Q t) :
    ∀ᵐ x : Plane₂ ∂volume, P x.ofLp.1 ∧ Q x.ofLp.2 := by
  have hs : ∀ᵐ z : ℝ × ℝ ∂pairs, P z.1 ∧ Q z.2 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hP,
      Measure.quasiMeasurePreserving_snd.ae hQ] with z hx hy
    exact ⟨hx,hy⟩
  exact Cube.split_preserving.quasiMeasurePreserving.ae hs

private theorem plane_sq (x : Plane₂) :
    (↑‖x‖ : ℂ)^2 = (↑x.ofLp.1 : ℂ)^2 + (↑x.ofLp.2 : ℂ)^2 := by
  have h := WithLp.prod_norm_sq_eq_of_L2 x
  simp only [Real.norm_eq_abs,sq_abs] at h
  exact_mod_cast h

private def tiltLinear (a b : ℂ) : Plane₂ →L[ℝ] ℂ :=
  a • Complex.ofRealCLM.comp (WithLp.fstL 2 ℝ ℝ ℝ) +
  b • Complex.ofRealCLM.comp (WithLp.sndL 2 ℝ ℝ ℝ)

private theorem tiltLinear_apply (a b : ℂ) (x : Plane₂) :
    tiltLinear a b x = a * x.ofLp.1 + b * x.ofLp.2 := rfl

set_option maxHeartbeats 800000 in
theorem cartesian_low (C : ℂ) {e f : ℕ → LineH} {s : ℝ} {u w : ℂ}
    (he : Low s u e) (hf : Low s w f) :
    let b := cartesian C e f
    TangentForm (b (0,0)) (b (1,0)) ∧ TangentForm (b (0,0)) (b (0,1)) ∧
      TangentForm (b (0,0)) (b (2,0) + b (0,2)) := by
  have h := coords_ae he hf
  refine ⟨⟨-u,0,tiltLinear s 0,?_⟩,⟨-w,0,tiltLinear 0 s,?_⟩,?_⟩
  · filter_upwards [h,cartesian_ae C e f 0 0,cartesian_ae C e f 1 0] with x hx h₀ h₁
    rw [h₀,h₁,hx.1.1,tiltLinear_apply]
    ring
  · filter_upwards [h,cartesian_ae C e f 0 0,cartesian_ae C e f 0 1] with x hx h₀ h₁
    rw [h₀,h₁,hx.2.1,tiltLinear_apply]
    ring
  · let r : ℂ := ↑(Real.sqrt 2)
    refine ⟨(u^2+w^2-2)/r, (s:ℂ)^2/r, tiltLinear (-2*s*u/r) (-2*s*w/r),?_⟩
    filter_upwards [h,cartesian_ae C e f 0 0,cartesian_ae C e f 2 0,cartesian_ae C e f 0 2,
      Lp.coeFn_add (cartesian C e f (2,0)) (cartesian C e f (0,2))] with x hx h₀ h₁ h₂ ha
    rw [ha,Pi.add_apply,h₀,h₁,h₂,hx.1.2,hx.2.2,tiltLinear_apply,plane_sq]
    unfold r
    ring

private theorem linear_split {a : ℂ} (ha : 0 < a.re) (L : Plane₂ →L[ℝ] ℂ) :
    ∃ c d : ℂ, ∀ x : Plane₂,
      L x = c * ↑(scale a * x.ofLp.1) + d * ↑(scale a * x.ofLp.2) := by
  let u : Plane₂ := WithLp.toLp 2 (1,0)
  let v : Plane₂ := WithLp.toLp 2 (0,1)
  refine ⟨L u / ↑(scale a), L v / ↑(scale a), fun x => ?_⟩
  have hx : x = x.ofLp.1 • u + x.ofLp.2 • v := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext <;> simp [u,v]
  have hs : (↑(scale a) : ℂ) ≠ 0 := by exact_mod_cast (scale_pos ha).ne'
  conv => lhs; rw [hx,map_add,map_smul,map_smul]
  simp only [Complex.real_smul,Complex.ofReal_mul]
  field_simp

private theorem unit_ae {a : ℂ} (ha : 0 < a.re) (c : ℂ) : ∀ᵐ t : ℝ ∂volume,
    unitPacket ha c t = (↑‖Line.Fock.packet ha c‖:ℂ)⁻¹ * Line.Fock.kernel a c t := by
  filter_upwards [Lp.coeFn_smul (↑‖Line.Fock.packet ha c‖:ℂ)⁻¹ (Line.Fock.packet ha c),
    packet_ae ha c] with t ht hc
  rw [unitPacket,ht,Pi.smul_apply,smul_eq_mul,hc]

set_option maxHeartbeats 800000 in
theorem width_packets {a : ℂ} {p : PlaneH} (hp : Width a p) :
    ∃ c d C : ℂ, ‖C‖ = 1 ∧
      p = C • Cube.separatedInput (unitPacket hp.2.1 c) (unitPacket hp.2.1 d) := by
  obtain ⟨h₀,ha,D,L,_,h⟩ := hp
  obtain ⟨c,d,hL⟩ := linear_split ha L
  let C : ℂ := D * ↑‖Line.Fock.packet ha c‖ * ↑‖Line.Fock.packet ha d‖
  have he : p = C • Cube.separatedInput (unitPacket ha c) (unitPacket ha d) := by
    apply Lp.ext
    filter_upwards [h,Lp.coeFn_smul C (Cube.separatedInput (unitPacket ha c) (unitPacket ha d)),
      Cube.factor_ae (unitPacket ha c) (unitPacket ha d),coords_ae (unit_ae ha c) (unit_ae ha d)]
      with x hx hs hb ht
    rw [hx,hs,Pi.smul_apply,smul_eq_mul,hb,ht.1,ht.2,Line.Fock.kernel,Line.Fock.kernel,
      mul_mul_mul_comm (_ : ℂ) (Complex.exp _) (_ : ℂ) (Complex.exp _),← Complex.exp_add,
      plane_sq,hL]
    have hc : (↑‖Line.Fock.packet ha c‖ : ℂ) ≠ 0 := by exact_mod_cast packet_ne ha c
    have hd : (↑‖Line.Fock.packet ha d‖ : ℂ) ≠ 0 := by exact_mod_cast packet_ne ha d
    unfold C
    field_simp
    congr 2
    ring
  refine ⟨c,d,C,?_,he⟩
  rw [he,norm_smul,Cube.factor_norm,(unit_width ha c).1,(unit_width ha d).1,
    one_mul,mul_one] at h₀
  exact h₀

end Strichartz.Free.Gauss.Signed
