import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonScoreParityV1_PZ37BLY
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL2
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Tactic.Module
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.LinearAlgebra.Quotient.Basic
import MGAP4D.MathlibAnalytic.NormalizedCompactHaarInversion
import MGAP4D.MathlibAnalytic.SpecialUnitaryWilsonPlaquetteEnergyInversion
import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2ThreeModeKrylovAdjacentPairHaarQuaternionOrbitComplexV5_PZ35D3
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Topology.UniformSpace.Dini
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.Pi

namespace MGAP4D.MathlibAnalytic
open MeasureTheory ProbabilityTheory InformationTheory Filter Set
open scoped ComplexOrder Classical BigOperators Topology ENNReal ProbabilityTheory InnerProductSpace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 600000

set_option maxRecDepth 6000

local notation "LinkGroupB" => Matrix.specialUnitaryGroup (Fin 2) ℂ
local instance : IsTopologicalGroup LinkGroupB := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace LinkGroupB := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology LinkGroupB := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace LinkGroupB := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace LinkGroupB := specialUnitaryGroupBorelSpace 2
local instance : IsProbabilityMeasure (normalizedCompactHaar LinkGroupB) :=
  normalizedCompactHaar_isProbabilityMeasure LinkGroupB
local notation "DH" => (normalizedCompactHaar LinkGroupB)
local notation "chi" => p4Q2PZ35C_originalOneLinkCharacter

theorem p4Q2PZ37BLYH_point (x β ε s : ℝ) (hx : 0 ≤ 1-x^2)
    (hb : 0 < β) (he : 0 < ε) (scale : 2*β*ε = 1)
    (hs : 0 < s) (sq : s^2 = (1+x)^2+ε^2) :
    β*(1-x)-3/2 ≤ (β/s-(1+x)/s^3)*(1-x^2)-3*x/s := by
  have h : 0 ≤ 1+x := by nlinarith
  have l : 0 ≤ 1-x := by nlinarith
  have a : 1+x ≤ s := by nlinarith [sq_nonneg ε]
  have b : s ≤ 1+x+ε := by nlinarith [mul_nonneg h he.le]
  have k : β*(1-x)*(s-(1+x)) ≤ (1-x)/2 := by
    have r := mul_le_mul_of_nonneg_left (show s-(1+x) ≤ ε by linarith) (mul_nonneg hb.le l)
    have q := congrArg (fun t : ℝ => t*(1-x)) scale
    change 2*β*ε*(1-x) = 1*(1-x) at q
    linarith only [r,q]
  have m : (1+x)*(1-x^2) ≤ (1-x)*s^2 := by
    linarith only [mul_le_mul_of_nonneg_left (show (1+x)^2 ≤ s^2 by nlinarith [sq_nonneg ε]) l]
  have q : (β*(1-x)-3/2)*s ≤ β*(1-x^2)-(1-x)-3*x := by linarith only [a,k]
  field_simp
  linarith only [m,mul_le_mul_of_nonneg_right q (sq_nonneg s)]

theorem p4Q2PZ37BLYH_bound (β : ℝ) (hb : 0 < β) :
    (∫ y : LinkGroupB, (β*(1-chi y)-3/2)*Real.exp (β*chi y) ∂DH) ≤ 0 := by
  let ε := 1/(2*β)
  have he : 0 < ε := by unfold ε; positivity
  have scale : 2*β*ε = 1 := by unfold ε; field_simp
  let s := fun x : ℝ => Real.sqrt ((1+x)^2+ε^2)
  let w := fun x : ℝ => Real.exp (β*x)
  let F := fun x => w x/s x
  let D := fun x => (β/s x-(1+x)/(s x)^3)*w x
  have hp (x : ℝ) : 0 < (1+x)^2+ε^2 := by positivity
  have hs (x : ℝ) : 0 < s x := Real.sqrt_pos.2 (hp x)
  have nz (x : ℝ) : s x ≠ 0 := (hs x).ne'
  have cs : Continuous s := by unfold s; fun_prop
  have cw : Continuous w := by unfold w; fun_prop
  have cf : Continuous F := cw.div cs nz
  have cD : Continuous D := by
    have cb : Continuous (fun _ : ℝ => β) := continuous_const
    have ca : Continuous (fun x : ℝ => 1+x) := by fun_prop
    exact ((cb.div cs nz).sub
      (ca.div (cs.pow 3) (fun x => pow_ne_zero 3 (nz x)))).mul cw
  have der (x : ℝ) : HasDerivAt F (D x) x := by
    have hw : HasDerivAt w (w x*β) x := by
      simpa only [mul_one] using ((hasDerivAt_id' x).const_mul β).exp
    have ht : HasDerivAt (fun y : ℝ => (1+y)^2+ε^2) (2*(1+x)) x := by
      convert ((((hasDerivAt_id' x).const_add 1).pow 2).add_const (ε^2)) using 1
      norm_num
    have ds : HasDerivAt s (2*(1+x)/(2*s x)) x := ht.sqrt (hp x).ne'
    convert hw.div ds (nz x) using 1
    unfold D
    have h := hs x
    field_simp
  let S := fun y : LinkGroupB => D (chi y)*(1-chi y^2)-3*F (chi y)*chi y
  let A := fun y : LinkGroupB => (β*(1-chi y)-3/2)*w (chi y)
  have c := p4Q2PZ37AWJ_char_cont
  have isc : Continuous S := by unfold S; fun_prop
  have ia : Continuous A := by unfold A; fun_prop
  have t : (∫ y, A y ∂DH) ≤ ∫ y, S y ∂DH := by
    apply integral_mono (ia.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (isc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    intro y
    have hz : 0 ≤ 1-chi y^2 := by
      rw [p4Q2PZ37BHA_frame]
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    have e := p4Q2PZ37BLYH_point (chi y) β ε (s (chi y)) hz hb he scale (hs _) (Real.sq_sqrt (hp _).le)
    have z := mul_le_mul_of_nonneg_right e (show 0 ≤ w (chi y) from (Real.exp_pos _).le)
    unfold A S F D
    simp only [div_eq_mul_inv] at z ⊢
    linarith only [z]
  exact t.trans (show (∫ y, S y ∂DH) ≤ 0 from (p4Q2PZ37BLT_stein F D cf cD der).le)

theorem p4Q2PZ37BLYH_mean (β : ℝ) (hb : 0 < β)
    (mass : 0 < ∫ y : LinkGroupB, Real.exp (β*chi y) ∂DH) :
    β*(1-(∫ y : LinkGroupB, chi y*Real.exp (β*chi y) ∂DH)/
      (∫ y : LinkGroupB, Real.exp (β*chi y) ∂DH)) ≤ 3/2 := by
  let w := fun y : LinkGroupB => Real.exp (β*chi y)
  have c := p4Q2PZ37AWJ_char_cont
  have cw : Continuous w := by unfold w; fun_prop
  have i := cw.integrable_of_hasCompactSupport (μ := DH) (HasCompactSupport.of_compactSpace _)
  have j : Integrable (fun y : LinkGroupB => chi y*w y) DH := (c.mul cw).integrable_of_hasCompactSupport (μ := DH) (HasCompactSupport.of_compactSpace _)
  have h := p4Q2PZ37BLYH_bound β hb
  have e (y : LinkGroupB) : (β*(1-chi y)-3/2)*Real.exp (β*chi y) =
      (β-3/2)*w y-β*(chi y*w y) := by unfold w; ring
  simp_rw [e] at h
  rw [integral_sub (i.const_mul (β-3/2)) (j.const_mul β),integral_const_mul,integral_const_mul] at h
  unfold w at h
  field_simp
  linarith only [h]

theorem p4Q2PZ37BLYH_gap (β ρ J C : ℝ) (hb : 4 ≤ β) (hr : ρ ≤ 1)
    (mean : β*(1-ρ) ≤ 3/2)
    (plus : 1+β*ρ/3-(β-ρ)/3 ≤ J-C)
    (minus : 1+β*ρ/3+(β-ρ)/3 ≤ J+C) :
    5/4 ≤ (2*J-1)^2-4*C^2 := by
  have l : 5/8 ≤ ρ := by nlinarith [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hr)]
  have a : 5/12 ≤ 2*J-1-2*C := by linarith
  have b : 3 ≤ 2*J-1+2*C := by nlinarith [mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ ρ by linarith)]
  linarith only [mul_le_mul a b (by norm_num) (by linarith : 0 ≤ 2*J-1-2*C)]

theorem p4Q2PZ37BLYH_mass (β : ℝ) (hb : 0 < β) :
    0 < ∫ y : LinkGroupB, Real.exp (β*chi y) ∂DH := by
  have c := p4Q2PZ37AWJ_char_cont
  have cw : Continuous (fun y : LinkGroupB => Real.exp (β*chi y)) := by fun_prop
  have h : (∫ _ : LinkGroupB, Real.exp (-β) ∂DH) ≤
      ∫ y : LinkGroupB, Real.exp (β*chi y) ∂DH := by
    apply integral_mono (integrable_const _) (cw.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    intro y
    have hz : 0 ≤ 1-chi y^2 := by
      rw [p4Q2PZ37BHA_frame]
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    apply Real.exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_left (show -1 ≤ chi y by nlinarith) hb.le]
  rw [integral_const] at h
  have z : (DH).real Set.univ = 1 := by simp
  rw [z,one_smul] at h
  exact (Real.exp_pos _).trans_le h

theorem p4Q2PZ37BLYH_stein (β : ℝ) :
    (∫ y : LinkGroupB, (β*(1-chi y^2)-3*chi y)*Real.exp (β*chi y) ∂DH) = 0 := by
  let w := fun x : ℝ => Real.exp (β*x)
  have hw (x : ℝ) : HasDerivAt w (w x*β) x := by
    simpa only [mul_one] using ((hasDerivAt_id' x).const_mul β).exp
  have cw : Continuous w := by unfold w; fun_prop
  have t := p4Q2PZ37BLT_stein w (fun x => w x*β) cw (cw.mul continuous_const) hw
  convert t using 1
  apply integral_congr_ae
  filter_upwards with y
  unfold w
  ring

theorem p4Q2PZ37BLYH_second (β : ℝ) :
    (∫ y : LinkGroupB, (β*chi y*(1-chi y^2)-(4*chi y^2-1))*Real.exp (β*chi y) ∂DH) = 0 := by
  let w := fun x : ℝ => Real.exp (β*x)
  let F := fun x : ℝ => x*w x
  let D := fun x : ℝ => 1*w x+x*(w x*β)
  have hd (x : ℝ) : HasDerivAt F (D x) x := by
    have hw : HasDerivAt w (w x*β) x := by
      simpa only [mul_one] using ((hasDerivAt_id' x).const_mul β).exp
    exact (hasDerivAt_id' x).mul hw
  have cf : Continuous F := by unfold F w; fun_prop
  have cd : Continuous D := by unfold D w; fun_prop
  have t := p4Q2PZ37BLT_stein F D cf cd hd
  convert t using 1
  apply integral_congr_ae
  filter_upwards with y
  unfold F D w
  ring

theorem p4Q2PZ37BLYH_project {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) (h : ⟪x,y⟫_ℝ = ‖y‖^2) :
    ‖y‖^2 ≤ ‖x‖^2 := by
  have e := sq_nonneg ‖x-y‖
  rw [norm_sub_sq_real,h] at e
  linarith

theorem p4Q2PZ37BLYH_moments (β ρ u v : ℝ)
    (one : β*(1-u) = 3*ρ) (two : β*(ρ-v) = 4*u-1) :
    (1+ρ)-2*β/3*(1-u)+β^2/9*((1-u)-(ρ-v)) = 1+β*ρ/3-(β-ρ)/3 ∧
    (1-ρ)+2*β/3*(1-u)+β^2/9*((1-u)+(ρ-v)) = 1+β*ρ/3+(β-ρ)/3 := by
  have t : β^2*(1-u) = 3*β*ρ := by rw [pow_two,mul_assoc,one]; ring
  have w : β^2*(ρ-v) = β*(4*u-1) := by rw [pow_two,mul_assoc,two]
  constructor <;> linarith only [one,t,w]

theorem p4Q2PZ37BLYH_upper (β : ℝ) (hb : 0 < β) :
    (∫ y : LinkGroupB, chi y*Real.exp (β*chi y) ∂DH)/
      (∫ y : LinkGroupB, Real.exp (β*chi y) ∂DH) ≤ 1 := by
  rw [div_le_iff₀ (p4Q2PZ37BLYH_mass β hb),one_mul]
  have c := p4Q2PZ37AWJ_char_cont
  have cw : Continuous (fun y : LinkGroupB => Real.exp (β*chi y)) := by fun_prop
  apply integral_mono ((c.mul cw).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (cw.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  intro y
  have hz : 0 ≤ 1-chi y^2 := by
    rw [p4Q2PZ37BHA_frame]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact mul_le_of_le_one_left (Real.exp_pos _).le (by nlinarith : chi y ≤ 1)

theorem p4Q2PZ37BLYH_minimum {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (β J C : ℝ) (hb : 4 ≤ β) (d e p m : E)
    (diag : ‖d‖^2 = J) (symm : ‖e‖^2 = J) (cross : ⟪d,e⟫_ℝ = -C)
    (a : ⟪d+e,p⟫_ℝ = ‖p‖^2) (b : ⟪d-e,m⟫_ℝ = ‖m‖^2)
    (ρ : ℝ) (law : ρ = (∫ y : LinkGroupB, chi y*Real.exp (β*chi y) ∂DH)/
      (∫ y : LinkGroupB, Real.exp (β*chi y) ∂DH))
    (plus : ‖p‖^2 = 2*(1+β*ρ/3-(β-ρ)/3))
    (minus : ‖m‖^2 = 2*(1+β*ρ/3+(β-ρ)/3)) :
    (16/15:ℝ)^2 < (2*J-1)^2-4*C^2 := by
  have h := p4Q2PZ37BLYH_project _ _ a
  have k := p4Q2PZ37BLYH_project _ _ b
  rw [plus,norm_add_sq_real,diag,symm,cross] at h
  rw [minus,norm_sub_sq_real,diag,symm,cross] at k
  have pos : 0 < β := by linarith
  have r : ρ ≤ 1 := by rw [law]; exact p4Q2PZ37BLYH_upper β pos
  have s : β*(1-ρ) ≤ 3/2 := by
    rw [law]
    exact p4Q2PZ37BLYH_mean β pos (p4Q2PZ37BLYH_mass β pos)
  exact lt_of_lt_of_le (by norm_num : (16/15:ℝ)^2 < 5/4)
    (p4Q2PZ37BLYH_gap β ρ J C hb r s (by linarith) (by linarith))

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLYH_point
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLYH_bound
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLYH_mean
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLYH_gap
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLYH_mass
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLYH_stein
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLYH_second
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLYH_project
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLYH_moments
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLYH_upper
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLYH_minimum
