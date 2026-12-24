import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralConditionalVarianceIncidenceScalingV5_PZ37BGQ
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

namespace MGAP4D.MathlibAnalytic
open MeasureTheory ProbabilityTheory InformationTheory Filter Set
open scoped ComplexOrder Classical BigOperators Topology ENNReal ProbabilityTheory InnerProductSpace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 600000

set_option maxRecDepth 6000
local notation "G" => Matrix.specialUnitaryGroup (Fin 2) ℂ
local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2
local instance : IsProbabilityMeasure (normalizedCompactHaar G) :=
  normalizedCompactHaar_isProbabilityMeasure G

local notation "chi" => p4Q2PZ35C_originalOneLinkCharacter
local notation "DH" => (normalizedCompactHaar G)
local notation "Quat" => p4Q2PZ35B_quaternionFamily

local notation "Site" => IntegerHypercubicVertex
local notation "IR" => integerHypercubicPlaquetteBoundaryEdge
local notation "Ix" => (Fin 3 × Bool)
local notation "Pot" => (fun (v : Ix → G) (y : G) => ∑ i : Ix, chi (y * v i))

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℂ
local notation "Proj" => (fun (v : Ix → G) (g : G) => ∑ i : Ix, chi (g⁻¹ * v i))
local notation "Wt" => (fun (v : Ix → G) (b : ℝ) (y : G) => Real.exp (b * Pot v y))
local notation "Part" => (fun (v : Ix → G) (b : ℝ) => ∫ y : G, Wt v b y ∂DH)
local notation "Resp" => (fun (v : Ix → G) (g : G) (b : ℝ) =>
  (∫ y : G, chi (y*g) * Wt v b y ∂DH) / Part v b)
local notation "Term" => (fun (v : Ix → G) (g : G) (b : ℝ) (n : ℕ) =>
  (∫ y : G, chi (y*g) * ((b * Pot v y)^n / (Nat.factorial n : ℝ)) ∂DH) / Part v b)
local notation "Low" => (fun (v : Ix → G) (g : G) (b : ℝ) (N : ℕ) =>
  ∑ n ∈ Finset.filter (fun n => ¬ Even n) (Finset.range N), Term v g b n)

local notation "Num" => (fun (v : Ix → G) (g : G) (b : ℝ) =>
  ∫ y : G, chi (y*g) * Wt v b y ∂DH)

local notation "IE" => IntegerHypercubicEdge
local notation "IP" => IntegerHypercubicPlaquette
local notation "Cfg" => (IE → G)
local notation "Inc" => p4Q2PZ37AYE_incident
local notation "IH" => p4Q2PZ37AYE_holonomy
local notation "Act" => p4Q2PZ37AYE_action
local notation "Patch" => p4Q2PZ37AYF_patch
local notation "Av" => p4Q2PZ37AYF_average
local notation "IW" => p4Q2PZ37AYF_weight
local notation "SK" => p4Q2PZ37AYY_singleKernel
local notation "Tip" => (fun e : IE => integerHypercubicShift (Prod.fst e) (Prod.snd e))
local notation "Gauge" => (fun (h : Site → G) (U : Cfg) (e : IE) =>
  h (Prod.fst e) * U e * (h (Tip e))⁻¹)
local notation "Put" => (fun (U : Cfg) (e : IE) (y : G) (f : IE) => ite (f = e) y (U f))
local notation "Chart" => (fun (e : IE) (p : Ix → IP) (j : Ix → Fin 4) =>
  Function.Injective p ∧ Finset.image p Finset.univ = Inc (Singleton.singleton e) ∧ (fun i : Ix => IR (p i) (j i)) = (fun _i : Ix => e))
local notation "Stap" => (fun (U : Cfg) (p : IP) (j : Fin 4) =>
  ite (j = 0) (U (IR p 1) * (U (IR p 2))⁻¹ * (U (IR p 3))⁻¹)
    (ite (j = 1) ((U (IR p 2))⁻¹ * (U (IR p 3))⁻¹ * U (IR p 0))
    (ite (j = 2) ((U (IR p 1))⁻¹ * (U (IR p 0))⁻¹ * U (IR p 3))
    (U (IR p 2) * (U (IR p 1))⁻¹ * (U (IR p 0))⁻¹))))
local notation "Six" => (fun (U : Cfg) (p : Ix → IP) (j : Ix → Fin 4) (i : Ix) =>
  Stap U (p i) (j i))
local notation "Chord" => (fun (g h : G) => Real.sqrt (2 - 2 * chi (g⁻¹*h)))


local notation "En" => (fun (g h : G) => 1 - chi (g⁻¹*h))
local notation "DeltaE" => (fun (v : Ix → G) (i k : Ix) =>
  ∑ l ∈ Finset.erase (Finset.erase Finset.univ i) k, (En (v k) (v l) - En (v i) (v l)))
local notation "DiffK" => (fun (e : IE) (p : Ix → IP) (b : ℝ) (i k : Ix) (U : Cfg) =>
  (∫ V, chi (IH V (p i)) ∂(SK b (Singleton.singleton e) U)) - (∫ V, chi (IH V (p k)) ∂(SK b (Singleton.singleton e) U)))


local notation "SideE" => (fun (p : Ix → IP) (j : Ix → Fin 4) (i k u : Ix) (U : Cfg) =>
  ∑ l ∈ Finset.erase (Finset.erase Finset.univ i) k, En (Six U p j u) (Six U p j l))
local notation "Mom" => (fun (μ : Measure Cfg) (f : Cfg → ℝ) =>
  ∫ U, (f U)^2 ∂μ)
local notation "CrossE" => (fun (μ : Measure Cfg) (f g : Cfg → ℝ) (c : ℝ) =>
  ∫ U, (f U - c)*(g U - c) ∂μ)


local notation "Perm4" => Equiv.Perm (Fin 4)
local notation "Bits" => (Fin 4 → Bool)
local notation "Un" => integerHypercubicUnit
local notation "Position" => (fun (σ : Perm4) (b : Bits) (x : Site) =>
  (fun j => ite (b (Equiv.symm σ j) = true) (-x (Equiv.symm σ j)) (x (Equiv.symm σ j)) : Site))
local notation "Offset" => (fun (σ : Perm4) (b : Bits) (i : Fin 4) =>
  ite (b i = true) (-Un (σ i)) (0 : Site))
local notation "Move" => (fun (σ : Perm4) (b : Bits) (e : IE) =>
  ((Position σ b (Prod.fst e) + Offset σ b (Prod.snd e), σ (Prod.snd e)) : IE))
local notation "Field" => (fun (σ : Perm4) (b : Bits) (U : Cfg) (e : IE) =>
  ite (b (Prod.snd e) = true) ((U (Move σ b e))⁻¹) (U (Move σ b e)))
local notation "Area" => (fun (σ : Perm4) (b : Bits) (D : Finset IE) =>
  Finset.image (Move σ b) D)

local notation "RootE" => (((0 : Site), (0 : Fin 4)) : IE)
local notation "Fan" => (fun i : Ix =>
  ((ite (Prod.snd i = true) (-Un (Fin.succ (Prod.fst i))) (0 : Site),
    Subtype.mk ((0 : Fin 4), Fin.succ (Prod.fst i)) (Fin.succ_pos (Prod.fst i))) : IP))
local notation "Slot" => (fun i : Ix => ite (Prod.snd i = true) (2 : Fin 4) (0 : Fin 4))
local notation "Flag" => (fun (c : Bool) (d : Fin 4) => ite (d = 0) false c)
local notation "FlipIx" => (fun (τ : Equiv.Perm (Fin 3)) (c : Bool) (i : Ix) =>
  ((τ (Prod.fst i), ite (c = true) (Bool.not (Prod.snd i)) (Prod.snd i)) : Ix))


local notation "Single" => p4Q2PZ37AYY_single
local instance bgrProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
    IsProbabilityMeasure (Single beta S A) := p4Q2PZ37AYY_single_probability beta S A
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

local notation "Local" => p4Q2PZ37AZE_local
local notation "Ball" => p4Q2PZ37AZG_ball
local notation "Obs" => C(Cfg, ℝ)

local notation "T1" => p4Q2PZ37BAY_semigroupL1
local notation "T2" => p4Q2PZ37BAA_semigroup
local notation "Embed" => p4Q2PZ37BAY_inclusion
local notation "I2[" μ "]" => (ContinuousMap.toLp (2 : ℝ≥0∞) μ ℝ)
local notation "Pair" => (fun (b : ℝ) (t : NNReal) (S : Finset IE) (A : Cfg) (f g : Obs) =>
  ⟪I2[Single b S A] g, T2 b S A (t : ℝ) (I2[Single b S A] f)⟫_ℝ)

local notation "Hil[" μ "]" => (Lp ℝ (2 : ℝ≥0∞) μ)
local notation "DT(" n ")" => ((1/2 : ℝ) ^ (n : ℕ))
local notation "Q(" T "," x "," n ")" =>
  (DT(n)⁻¹ * ⟪x,x - T (Real.toNNReal DT(n)) x⟫_ℝ)
local notation "Heat(" T "," x ")" => (⨆ n : ℕ, Q(T,x,n))
local notation "ReadAt" => (fun (r : IE ≃ IE) (U : Cfg) (l : IE) => U (r l))
local notation "Arm" => (fun (a : Ix × Fin 3) =>
  ite (Prod.snd (Prod.fst a) = true)
    (ite (Prod.snd a = 0) ((-Un (Fin.succ (Prod.fst (Prod.fst a))) + Un 0,Fin.succ (Prod.fst (Prod.fst a))) : IE)
     (ite (Prod.snd a = 1) ((-Un (Fin.succ (Prod.fst (Prod.fst a))),0) : IE)
       ((-Un (Fin.succ (Prod.fst (Prod.fst a))),Fin.succ (Prod.fst (Prod.fst a))) : IE)))
    (ite (Prod.snd a = 0) ((Un 0,Fin.succ (Prod.fst (Prod.fst a))) : IE)
     (ite (Prod.snd a = 1) ((Un (Fin.succ (Prod.fst (Prod.fst a))),0) : IE)
       ((0,Fin.succ (Prod.fst (Prod.fst a))) : IE))))
local notation "Foot" => (fun r : IE ≃ IE => Finset.image (fun a => r (Arm a)) Finset.univ)
local notation "MixCfg" => (fun (U V : Cfg) (s : Finset IE) (e : IE) => ite (e ∈ s) (V e) (U e))


local notation "Lift" => (fun (b : ℝ) (S : Finset IE) (A : Cfg) =>
  ContinuousMap.toLp (2 : ℝ≥0∞) (Single b S A) ℝ)
local notation "CStep" => (fun (b : ℝ) (f : C(Cfg,ℝ)) (e : IE) =>
  p4Q2PZ37AZS_refreshMap b (Singleton.singleton e : Finset IE) f)
local notation "Gen" => p4Q2PZ37AZU_generator
local notation "Residual" => (fun (b : ℝ) (f : Obs) (e : IE) => f - CStep b f e)
local notation "CostQ" => (fun (b : ℝ) (μ : Measure Cfg) [h : IsProbabilityMeasure μ] (f : Obs) (e : IE) =>
  ‖I2[μ] (Residual b f e)‖^2)
local notation "Mask" => (fun D : Finset IE => fun A : Cfg => Patch D A (fun _ => 1))
local notation "Ext" => (fun D : Finset IE => MeasurableSpace.comap (Mask D) (inferInstance : MeasurableSpace Cfg))

local notation "WordR" => (fun (c : Bool) (x y z : G) =>
  ite (c = true) (x⁻¹ * y⁻¹ * z) (x * y⁻¹ * z⁻¹))
local notation "WE" => (fun (p : IP) (U : Cfg) => 1 - chi (IH U p))
local notation "ShiftR" => (fun (r : IE ≃ IE) (x : Site) =>
  Finset.image (fun l : IE => (Prod.fst l + x,Prod.snd l)) (Foot r))

theorem p4Q2PZ37BGR_isometry (x y z : G) :
    Chord (z*x) (z*y) = Chord x y ∧ Chord (x*z) (y*z) = Chord x y ∧
    Chord x⁻¹ y⁻¹ = Chord x y := by
  have cyc (a b : G) : chi (a*b) = chi (b*a) := by
    simpa only [mul_assoc,mul_inv_cancel,one_mul,mul_one] using (p4Q2PZ37BCO_character (b*a) a).2
  have h : chi ((x⁻¹)⁻¹ * y⁻¹) = chi (x⁻¹ * y) := by
    rw [inv_inv,cyc,← p4Q2PZ37BGH_inv (y⁻¹*x),mul_inv_rev,inv_inv]
  have l : (z*x)⁻¹ * (z*y) = x⁻¹*y := by group
  have r : (x*z)⁻¹ * (y*z) = z⁻¹*(x⁻¹*y)*z := by group
  refine ⟨?_,?_,?_⟩
  · simp only [l]
  · simp only [r,(p4Q2PZ37BDJ_char 0).2.2.2.1]
  · simp only [h]

theorem p4Q2PZ37BGR_word (c : Bool) (x y z w : G) :
    Chord (WordR c x y z) (WordR c w y z) = Chord x w ∧
    Chord (WordR c x y z) (WordR c x w z) = Chord y w ∧
    Chord (WordR c x y z) (WordR c x y w) = Chord z w := by
  have L (a b d : G) := (p4Q2PZ37BGR_isometry a b d).1
  have R (a b d : G) := (p4Q2PZ37BGR_isometry a b d).2.1
  have I (a b : G) := (p4Q2PZ37BGR_isometry a b 1).2.2
  cases c
  · exact ⟨(R _ _ z⁻¹).trans (R x w y⁻¹),(R _ _ z⁻¹).trans ((L _ _ x).trans (I y w)),
      (L _ _ (x*y⁻¹)).trans (I z w)⟩
  · exact ⟨(R _ _ z).trans ((R _ _ y⁻¹).trans (I x w)),(R _ _ z).trans ((L _ _ x⁻¹).trans (I y w)),
      L z w (x⁻¹*y⁻¹)⟩

theorem p4Q2PZ37BGR_link (r : IE ≃ IE) (U : Cfg) (y : G) (u : Ix) (t : Fin 3) :
    let e := r (Arm (u,t))
    Chord (Six (ReadAt r U) Fan Slot u) (Six (ReadAt r (Put U e y)) Fan Slot u) =
      Chord (U e) y := by
  intro e
  let a := fun j : Fin 3 => r (Arm (u,j))
  have word (V : Cfg) : Six (ReadAt r V) Fan Slot u = WordR u.2 (V (a 0)) (V (a 1)) (V (a 2)) := by
    rcases u with ⟨d,b⟩
    cases b
    · exact (p4Q2PZ37BGO_words (ReadAt r V) d).1
    · exact (p4Q2PZ37BGO_words (ReadAt r V) d).2
  have eq (j : Fin 3) : Put U e y (a j) = if j = t then y else U (a j) := by
    have he : a j = e ↔ j = t :=
      ⟨fun h => congrArg Prod.snd (p4Q2PZ37BGQ_arms.1 (r.injective h)),fun h => congrArg a h⟩
    simp only [he]
  rw [word U,word (Put U e y),eq 0,eq 1,eq 2]
  change _ = Chord (U (a t)) y
  have hw := p4Q2PZ37BGR_word u.2 (U (a 0)) (U (a 1)) (U (a 2)) y
  fin_cases t
  · exact hw.1
  · exact hw.2.1
  · exact hw.2.2

theorem p4Q2PZ37BGR_direct (r : IE ≃ IE) (U : Cfg) (y : G) (i k u : Ix)
    (t : Fin 3) (ne : i ≠ k) :
    let e := r (Arm (u,t))
    let s := (Finset.univ.erase i).erase k
    |SideE Fan Slot i k k (ReadAt r U) - SideE Fan Slot i k k (ReadAt r (Put U e y))| ≤
      (if k = u then 4 else if u ∈ s then 1 else 0) * Chord (U e) y := by
  intro e s
  exact (p4Q2PZ37BGQ_update r U y i k u t ne).trans_eq
    (congrArg (fun d : ℝ => (if k = u then 4 else if u ∈ s then 1 else 0) * d)
      (p4Q2PZ37BGR_link r U y u t))

theorem p4Q2PZ37BGR_min (ν : Measure Cfg) [IsProbabilityMeasure ν] (f : Obs) (c : ℝ) :
    (∫ V, (f V - ∫ W, f W ∂ν)^2 ∂ν) ≤ ∫ V, (f V - c)^2 ∂ν := by
  let m := ∫ W, f W ∂ν
  have hf := f.continuous.integrable_of_hasCompactSupport (μ := ν) (HasCompactSupport.of_compactSpace _)
  have h (a : ℝ) : (∫ V, (f V - a)^2 ∂ν) = (∫ V, f V ^ 2 ∂ν) - 2*a*m + a^2 := by
    have hi := (f.continuous.pow 2).integrable_of_hasCompactSupport (μ := ν) (HasCompactSupport.of_compactSpace _)
    have hj := hf.const_mul (2*a)
    simp_rw [show ∀ V, (f V - a)^2 = f V ^ 2 - 2*a*f V + a^2 from fun V => by ring]
    have hk : Integrable (fun V => f V ^ 2 - 2*a*f V) ν := hi.sub hj
    rw [integral_add hk (integrable_const _),integral_sub hi hj,integral_const_mul,
      integral_const,probReal_univ,one_smul]
  change (∫ V, (f V - m)^2 ∂ν) ≤ _
  rw [h m,h c]
  linarith only [sq_nonneg (m-c)]

theorem p4Q2PZ37BGR_patch (b : ℝ) (D : Finset IE) (U : Cfg)
    (f g : Cfg → ℝ) (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x : D → G, f (Patch D U x) ≤ g (Patch D U x)) :
    (∫ V, f V ∂Single b D U) ≤ ∫ V, g V ∂Single b D U := by
  have hp : Continuous (Patch D U) :=
    (p4Q2PZ37AYF_patch_cont D).comp (continuous_const.prodMk continuous_id)
  have hi := hf.integrable_of_hasCompactSupport (μ := Single b D U) (HasCompactSupport.of_compactSpace _)
  have hj := hg.integrable_of_hasCompactSupport (μ := Single b D U) (HasCompactSupport.of_compactSpace _)
  unfold p4Q2PZ37AYY_single at hi hj ⊢
  rw [integral_map_of_stronglyMeasurable hp.measurable hf.stronglyMeasurable,
      integral_map_of_stronglyMeasurable hp.measurable hg.stronglyMeasurable]
  exact integral_mono (hi.comp_measurable hp.measurable) (hj.comp_measurable hp.measurable) h

theorem p4Q2PZ37BGR_variance (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ D : Finset IE, SK b D ∘ₘ μ = μ) (f : Obs) (p : IP) (j : Fin 4)
    (L : ℝ) (lip : ∀ U y, |f U - f (Put U (IR p j) y)| ≤ L * Chord (U (IR p j)) y) :
    CostQ b μ f (IR p j) ≤ 2*L^2 * ∫ U, WE p U ∂μ := by
  let e := IR p j
  let D : Finset IE := {e}
  let z := Residual b f e
  let w := fun V : Cfg => 2*L^2 * WE p V
  have hw : Continuous w := continuous_const.mul (continuous_const.sub
    (p4Q2PZ37AWJ_char_cont.comp (p4Q2PZ37AYF_holonomy_cont p)))
  have dlr (g : Cfg → ℝ) (hg : Continuous g) :
      Integrable (fun U => ∫ V, g V ∂Single b D U) μ ∧
      (∫ V, g V ∂μ) = ∫ U, ∫ V, g V ∂Single b D U ∂μ := by
    have h := p4Q2PZ37BBZ_integrate b D μ g
      (by rw [hi D]; exact hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    rw [hi D] at h
    exact h
  have hz := dlr (fun V => z V * z V) (z.continuous.mul z.continuous)
  have he := dlr w hw
  refine (p4Q2PZ37BCA_square μ z).le.trans ?_
  rw [← integral_const_mul]
  change (∫ V, z V * z V ∂μ) ≤ ∫ V, w V ∂μ
  rw [hz.2,he.2]
  refine integral_mono hz.1 he.1 (fun U => ?_)
  let m := ∫ V, f V ∂Single b D U
  let y := (Stap U p j)⁻¹
  let c := f (Put U e y)
  have step (a : ℝ) : Continuous (fun V => (f V - a)^2) := (f.continuous.sub continuous_const).pow 2
  refine le_trans (p4Q2PZ37BGR_patch b D U _ (fun V => (f V - m)^2)
    (z.continuous.mul z.continuous) (step m) ?_) ((p4Q2PZ37BGR_min (Single b D U) f c).trans ?_)
  · intro x
    have h : CStep b f e (Patch D U x) = m := by
      change (∫ V, f V ∂Single b D (Patch D U x)) = ∫ V, f V ∂Single b D U
      rw [p4Q2PZ37AYY_single_expectation b D (Patch D U x) f f.continuous,
        p4Q2PZ37AYY_single_expectation b D U f f.continuous]
      exact p4Q2PZ37AYY_conditional_patch b D U f x
    change (f (Patch D U x) - CStep b f e (Patch D U x)) *
      (f (Patch D U x) - CStep b f e (Patch D U x)) ≤ _
    rw [h,← pow_two]
  · apply p4Q2PZ37BGR_patch b D U _ _ (step c) hw
    intro x
    let v := x ⟨e,Finset.mem_singleton_self _⟩
    have eq : Patch D U x = Put U e v := by
      funext t
      by_cases h : t = e
      · subst t
        simp [p4Q2PZ37AYF_patch,D,v]
      · have hn : t ∉ D := fun ht => h (Finset.mem_singleton.mp ht)
        simp only [p4Q2PZ37AYF_patch,dif_neg hn,if_neg h]
    have hh := lip (Put U e v) y
    have put : Put (Put U e v) e y = Put U e y := by
      funext t
      by_cases ht : t = e <;> simp [ht]
    change |f (Put U e v) - f (Put (Put U e v) e y)| ≤ L * Chord (Put U e v e) y at hh
    rw [put,show Put U e v e = v by simp] at hh
    rw [eq]
    change (f (Put U e v) - f (Put U e y))^2 ≤ 2*L^2 * (1 - chi (IH (Put U (IR p j) v) p))
    rw [← sq_abs,p4Q2PZ37BGL_face]
    refine (pow_le_pow_left₀ (abs_nonneg _) hh 2).trans_eq ?_
    rw [mul_pow,p4Q2PZ37BGM_square]
    change L^2 * (2*(1-chi (v⁻¹*(Stap U p j)⁻¹))) = _
    rw [← mul_inv_rev,p4Q2PZ37BGH_inv]
    have cyc (a d : G) : chi (a*d) = chi (d*a) := by
      simpa only [mul_assoc,mul_inv_cancel,one_mul,mul_one] using (p4Q2PZ37BCO_character (d*a) a).2
    rw [cyc (Stap U p j) v]
    ring

theorem p4Q2PZ37BGR_density (b : ℝ) (e : IE) (p : Ix → IP) (j : Ix → Fin 4)
    (chart : Chart e p j) (U : Cfg) (x y : G) :
    IW b {e} (Put U e x) / IW b {e} (Put U e y) ≤ Real.exp (12*|b|) := by
  have h (z : G) : |Pot (Six U p j) z| ≤ 6 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset Ix)) =>
      p4Q2PZ37AWJ_char_abs (z * Six U p j i))).trans ?_
    norm_num [Fintype.card_prod]
  unfold p4Q2PZ37AYF_weight
  rw [← Real.exp_sub,p4Q2PZ37BGL_action e p j chart U x,p4Q2PZ37BGL_action e p j chart U y,
    Real.exp_le_exp]
  let a := Pot (Six U p j) x
  let d := Pot (Six U p j) y
  have hh : |a-d| ≤ 12 := (abs_sub _ _).trans ((add_le_add (h x) (h y)).trans (by norm_num))
  have he : b*(a-d) ≤ |b| * 12 := (le_abs_self (b*(a-d))).trans (by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hh (abs_nonneg b))
  change -b*(6-a) - -b*(6-d) ≤ _
  linarith only [he]

theorem p4Q2PZ37BGR_product {ι : Type} (J : Finset ι) (b : ℝ) (ρ : ι → ℝ)
    (hj : J.card ≤ 18) (hp : ∀ i ∈ J, 0 ≤ ρ i)
    (hd : ∀ i ∈ J, ρ i ≤ Real.exp (12*|b|)) :
    (∏ i ∈ J, ρ i) ≤ Real.exp (216*|b|) := by
  refine (Finset.prod_le_prod hp hd).trans ?_
  rw [Finset.prod_const,← Real.exp_nat_mul,Real.exp_le_exp]
  have hh : (J.card : ℝ) ≤ 18 := by exact_mod_cast hj
  linarith only [mul_le_mul_of_nonneg_right hh (abs_nonneg b)]

theorem p4Q2PZ37BGR_load (r : IE ≃ IE) (s : Finset Site) (D : Finset IE)
    (w : Site → IE → ℝ) (u : IE → ℝ) (R : ℝ) (hr : 0 ≤ R)
    (sub : ∀ x ∈ s, ShiftR r x ⊆ D) (hu : ∀ e ∈ D, 0 ≤ u e)
    (step : ∀ x ∈ s, ∀ e ∈ ShiftR r x, |w x e| ≤ 18 * R * u e) :
    (∑ x ∈ s, |∑ e ∈ ShiftR r x, w x e|) ≤ (324 * R) * ∑ e ∈ D, u e := by
  refine p4Q2PZ37BGP_load s D (ShiftR r) w u (324*R) sub ?_
  intro e he
  rw [← Finset.sum_filter]
  let t := s.filter (fun x => e ∈ ShiftR r x)
  have h : t.card ≤ 18 := by
    simpa only [t,Finset.mem_image] using p4Q2PZ37BGQ_congestion r s e
  have ht : (t.card : ℝ) ≤ 18 := by exact_mod_cast h
  have bd (x : Site) (hx : x ∈ t) : |w x e| ≤ 18 * R * u e :=
    step x (Finset.mem_filter.mp hx).1 e (Finset.mem_filter.mp hx).2
  refine (Finset.sum_le_sum bd).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  have hn := hu e he
  exact (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ 18*R*u e)).trans_eq (by ring)

theorem p4Q2PZ37BGR_congestion (r : IE ≃ IE) (s : Finset Site) (D : Finset IE)
    (w : Site → IE → ℝ) (u : IE → ℝ) (ρ : Site → IE → ℝ) (R : ℝ) (hr : 0 ≤ R)
    (sub : ∀ x ∈ s, ShiftR r x ⊆ D) (hu : ∀ e ∈ D, 0 ≤ u e)
    (bd : ∀ x ∈ s, ∀ e ∈ ShiftR r x, ρ x e ≤ R)
    (step : ∀ x ∈ s, ∀ e ∈ ShiftR r x, |w x e| ≤ ρ x e * u e) :
    (∑ x ∈ s, (ShiftR r x).card * |∑ e ∈ ShiftR r x, w x e|) ≤
      (324 * R) * ∑ e ∈ D, u e := by
  have h (x : Site) : ((ShiftR r x).card : ℝ) ≤ 18 := by
    have hc : (ShiftR r x).card ≤ (Foot r).card := Finset.card_image_le
    rw [p4Q2PZ37BGQ_arms.2 r] at hc
    exact_mod_cast hc
  have eq (J : Finset IE) (v : IE → ℝ) (n : ℝ) (hn : 0 ≤ n) :
      n * |∑ e ∈ J, v e| = |∑ e ∈ J, n * v e| := by
    rw [← Finset.mul_sum,abs_mul,abs_of_nonneg hn]
  let W := fun (x : Site) (e : IE) => ((ShiftR r x).card : ℝ) * w x e
  have H : (∑ x ∈ s, (ShiftR r x).card * |∑ e ∈ ShiftR r x, w x e|) =
      ∑ x ∈ s, |∑ e ∈ ShiftR r x, W x e| :=
    Finset.sum_congr rfl (fun x _ => eq (ShiftR r x) (w x) _ (Nat.cast_nonneg _))
  refine H.le.trans (p4Q2PZ37BGR_load r s D W u R hr sub hu ?_)
  have aux (n v a : ℝ) (hn : 0 ≤ n) (hn' : n ≤ 18) (hv : |v| ≤ R*a) :
      |n*v| ≤ 18*R*a := by
    rw [abs_mul,abs_of_nonneg hn,mul_assoc]
    exact mul_le_mul hn' hv (abs_nonneg _) (by norm_num)
  intro x hx e he
  exact aux _ _ _ (Nat.cast_nonneg _) (h x)
    ((step x hx e he).trans (mul_le_mul_of_nonneg_right (bd x hx e he) (hu e (sub x hx he))))

theorem p4Q2PZ37BGR_row
    (s : Finset (Fin 3 → ℤ)) (i : (Fin 3 → ℤ)) (F : (Fin 3 → ℤ) → ℝ) (b : (Fin 3 → ℤ) → (Fin 3 → ℤ))
    (a m C : ℝ) (ha : 0 < a) (hC : 0 ≤ C)
    (β : ℝ) (hb : |β| ≤ 1/6912) (r : ℕ) (u v c : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (rate : 3*((2*m)*a) ≤ 7/23040) (pref : max (u*v) c * Real.exp ((7/23040 : ℝ)*(r : ℝ)) ≤ C)
    (mix : ∀ l ∈ s, ∃ n : ℕ, (((l 0 - i 0).natAbs : ℝ) + (l 1 - i 1).natAbs + (l 2 - i 2).natAbs) ≤ 3 * (n : ℝ) ∧ |F l| ≤ u*v ∧
      (r < n → |F l| ≤ c * Real.exp (-(7/23040 : ℝ)*((n-r : ℕ) : ℝ))))
    (near : ∀ l ∈ s, a < Real.exp (-(m*a) * (((l 0 - i 0).natAbs : ℝ) + (l 1 - i 1).natAbs + (l 2 - i 2).natAbs)) →
      ∃ (R B : ℝ), 0 ≤ R ∧ |∑ k ∈ s, if b k = l then F k else 0| ≤ 324*R*B ∧
        324*R*B ≤ a*C*Real.exp (-(m*a)*(((l 0 - i 0).natAbs : ℝ) + (l 1 - i 1).natAbs + (l 2 - i 2).natAbs)))
    (far : ∀ l ∈ s, Real.exp (-(m*a) * (((l 0 - i 0).natAbs : ℝ) + (l 1 - i 1).natAbs + (l 2 - i 2).natAbs)) ≤ a → ∀ k ∈ s, b k = l ↔ k = l)
    (_stay : ∀ k ∈ s, b k ∈ s) (A : ℝ) (haA : a ≤ A) (hm : 0 < m) :
    (∑ l ∈ s, a^3 * Real.exp ((m/2*a)*(((l 0 - i 0).natAbs : ℝ) + (l 1 - i 1).natAbs + (l 2 - i 2).natAbs)) *
      |∑ k ∈ s, if b k = l then F k else 0|) ≤ a*C*(A+2/(m/2))^3 := by
  refine p4Q2PZ37BGC_row s a A (m/2) ha haA (by positivity) i _ (a*C) (mul_nonneg ha.le hC) ?_
  intro l hl
  have h : |∑ k ∈ s, if b k = l then F k else 0| ≤ a*C * Real.exp (-(m*a) * (((l 0 - i 0).natAbs : ℝ) + (l 1 - i 1).natAbs + (l 2 - i 2).natAbs)) := by
    rcases le_or_gt (Real.exp (-(m*a) * (((l 0 - i 0).natAbs : ℝ) + (l 1 - i 1).natAbs + (l 2 - i 2).natAbs))) a with h | h
    · rw [Finset.sum_eq_single_of_mem l hl]
      · rw [if_pos ((far l hl h l hl).2 rfl)]
        obtain ⟨n,sep,bd,dec⟩ := mix l hl
        have hx := p4Q2PZ37BGF_yoshida β hb r n (F l) u v c m a hu hv i l sep rate
          (mul_nonneg hm.le ha.le) bd dec
        exact p4Q2PZ37BGF_tail _ C m a _ hC
          (hx.trans (mul_le_mul_of_nonneg_right pref (Real.exp_pos _).le)) h
      · intro k hk ne
        exact if_neg (fun e => ne ((far l hl h k hk).1 e))
    · obtain ⟨R,B,_,bd,cap⟩ := near l hl h
      exact bd.trans cap
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ a^3 * Real.exp ((m/2*a)*(((l 0 - i 0).natAbs : ℝ) + (l 1 - i 1).natAbs + (l 2 - i 2).natAbs)))).trans_eq ?_
  let d := (((l 0 - i 0).natAbs : ℝ) + (l 1 - i 1).natAbs + (l 2 - i 2).natAbs)
  have eq : Real.exp ((m/2*a)*d) * Real.exp (-(m*a)*d) = Real.exp (-(m/2*a)*d) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [← eq]
  ring

theorem p4Q2PZ37BGR_path (J : Finset IE) (f : Cfg → ℝ) (hl : Local J f) (U V : Cfg) :
    ∃ w : IE → ℝ, (f U - f V)^2 ≤ (J.card : ℝ) * ∑ e ∈ J, (w e)^2 ∧
      ∀ e ∈ J, ∃ S : Finset IE, S ⊆ J ∧ e ∉ S ∧
        w e = f (MixCfg U V S) - f (Put (MixCfg U V S) e (V e)) := by
  obtain ⟨w,eq,hw⟩ := p4Q2PZ37BGP_path J f hl U V
  refine ⟨w,?_,hw⟩
  rw [eq]
  simpa using (Finset.sum_mul_sq_le_sq_mul_sq J (fun _ => (1 : ℝ)) w)

theorem p4Q2PZ37BGR_scale (a b D m R : ℝ) (ha : 0 < a) (hb : b ≠ 0)
    (hd : 0 < D) (hm : 0 < m) (hr : 0 < R) :
    b^2 * (18*m) * (324*R) ≤ a^2 * D ↔
      Real.log 18 + Real.log 324 + Real.log R + 2*Real.log |b| - 2*Real.log a - Real.log D ≤
        -Real.log m := by
  rw [show b^2 * (18*m) * (324*R) = b^2 * (18*(m*(324*R))) by ring,
    p4Q2PZ37BGQ_scale a b D _ ha hb hd (by positivity),
    Real.log_mul hm.ne' (by positivity),Real.log_mul (by norm_num : (324:ℝ) ≠ 0) hr.ne']
  constructor <;> intro h <;> linarith only [h]

theorem p4Q2PZ37BGR_asymptotic (a b D m R : ℕ → ℝ) (K : ℝ)
    (ha : Tendsto a atTop (𝓝 0)) (hm : ∀ᶠ n in atTop, 0 < m n)
    (hb : ∀ᶠ n in atTop, 1 ≤ |b n|) (hr : ∀ᶠ n in atTop, 1 ≤ R n)
    (hd : ∀ᶠ n in atTop, D n ≤ K)
    (budget : ∀ᶠ n in atTop, b n^2 * (18*m n) * (324*R n) ≤ a n^2 * D n) :
    Tendsto (fun n => -Real.log (m n)) atTop atTop := by
  refine tendsto_atTop.2 (fun c => ?_)
  have h : Tendsto (fun n => a n ^ 2 * K) atTop (𝓝 0) := by simpa using (ha.pow 2).mul_const K
  filter_upwards [h.eventually (gt_mem_nhds (Real.exp_pos (-c))),hm,hb,hr,hd,budget]
    with n hn pos bn rn dn bd
  have sq : 1 ≤ b n ^ 2 := by
    rw [← sq_abs]
    nlinarith only [bn,sq_nonneg (|b n| - 1)]
  have h1 : m n ≤ b n^2 * (18*m n) :=
    (show m n ≤ 18*m n by linarith only [pos]).trans (le_mul_of_one_le_left (by positivity) sq)
  have h2 := h1.trans (le_mul_of_one_le_right (by positivity) (show 1 ≤ 324*R n by linarith only [rn]))
  have h3 := (h2.trans (bd.trans (mul_le_mul_of_nonneg_left dn (sq_nonneg _)))).trans hn.le
  have h4 := Real.log_le_log pos h3
  rw [Real.log_exp] at h4
  linarith only [h4]

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGR_isometry
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGR_word
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGR_link
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGR_direct
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGR_min
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGR_patch
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGR_variance
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGR_density
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGR_product
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGR_load
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGR_congestion
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGR_row
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGR_path
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGR_scale
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGR_asymptotic
