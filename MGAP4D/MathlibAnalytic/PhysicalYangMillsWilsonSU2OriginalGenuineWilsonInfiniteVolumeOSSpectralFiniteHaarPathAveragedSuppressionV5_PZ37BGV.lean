import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralSignedOrbitsDLROddCancellationV5_PZ37BGU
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
local instance bgvProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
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

local notation "CoefS" => (fun (i k u : Ix) =>
  ite (k = u) (4 : ℝ) (ite (u ∈ Finset.erase (Finset.erase Finset.univ i) k) 1 0))
local notation "SideS" => (fun (r : IE ≃ IE) (i k u : Ix) (U : Cfg) =>
  SideE Fan Slot i k u (ReadAt r U))

local notation "WingsT" => (fun (d : Fin 3) =>
  Finset.image Arm (Finset.filter (fun a : Ix × Fin 3 => Prod.fst (Prod.fst a) ≠ d) Finset.univ))
local notation "FullT" => (Finset.image Arm Finset.univ)
local notation "InvT" => (fun (c : Bool) (x : G) => ite (c = true) x⁻¹ x)

local notation "IdxU" => (Ix × Fin 3)
local notation "OppU" => (fun (i k : Ix) => decide (Prod.snd i ≠ Prod.snd k))
local notation "MateU" => (fun (i k : Ix) (a : IdxU) =>
  ((FlipIx (Equiv.swap (Prod.fst i) (Prod.fst k)) (OppU i k) (Prod.fst a),Prod.snd a) : IdxU))
local notation "RankU" => (fun a : IdxU =>
  2 * Fin.val (Prod.fst (Prod.fst a)) + ite (Prod.snd (Prod.fst a) = true) 1 0)
local notation "PairsU" => (fun (i k : Ix) =>
  Finset.filter (fun a : IdxU => RankU a < RankU (MateU i k a)) Finset.univ)
local notation "ActiveU" => (fun (i k : Ix) =>
  Finset.filter (fun a : IdxU => MateU i k a ≠ a) Finset.univ)
local notation "AxisU" => (fun (i k : Ix) =>
  Equiv.swap (Fin.succ (Prod.fst i)) (Fin.succ (Prod.fst k)))
local notation "MarkU" => (fun (i k : Ix) => Flag (OppU i k))
local notation "StepsU" => (fun (i k : Ix) =>
  Finset.product (PairsU i k) (Finset.univ : Finset (Fin 3)))
local notation "LinkU" => (fun (i k : Ix) (a : IdxU × Fin 3) =>
  Arm (ite (Prod.snd a = 1) (MateU i k (Prod.fst a)) (Prod.fst a)))
local notation "AtU" => (fun (e : IE) (x : Site) => ((Prod.fst e + x,Prod.snd e) : IE))
local notation "HaarU" => p4Q2PZ37AYF_haar
local notation "SymU" => (fun (v : Ix → G) (g : G) (b : ℝ) (n : ℕ) (y : G) =>
  chi (y*g)*((b*Pot v y)^n / (Nat.factorial n : ℝ)))


set_option quotPrecheck false
local notation "GoodV" => (fun (D : Finset IE) (T : Cfg → Cfg) =>
  Continuous T ∧ ∀ A : Cfg, ∃ S : (↥D → G) → (↥D → G),
    MeasurePreserving S (HaarU D) (HaarU D) ∧ ∀ x, T (Patch D A x) = Patch D A (S x))
set_option quotPrecheck true
local notation "PairV" => (fun (e d : IE) (H : G × G → G × G) (U : Cfg) (l : IE) =>
  ite (l = e) (Prod.fst (H (U e,U d))) (ite (l = d) (Prod.snd (H (U e,U d))) (U l)))
local notation "FirstV" => (fun z : G × G => (Prod.fst z * Prod.snd z,Prod.snd z))
local notation "MidV" => (fun (c : Bool) (z : G × G) =>
  (Prod.fst z,InvT c (Prod.fst z * (Prod.snd z)⁻¹)))
local notation "LastV" => (fun (c : Bool) (z : G × G) =>
  (InvT c ((InvT c (Prod.snd z))⁻¹ * Prod.fst z),Prod.snd z))
local notation "BlockV" => (fun (e d : IE) (c : Bool) =>
  PairV e d (LastV c) ∘ (PairV e d (MidV c) ∘ PairV e d FirstV))
local notation "EndV" => (fun (i k : Ix) (a : IdxU) =>
  BlockV (Arm a) (Arm (MateU i k a)) (MarkU i k (Prod.snd (Arm a))))
local notation "DomV" => (fun (i k : Ix) => Finset.image Arm (ActiveU i k))
local notation "SwapV" => (fun (i k : Ix) => Field (AxisU i k) (MarkU i k))
local notation "RateV" => (fun (i k : Ix) (b : ℝ) =>
  Real.exp (2*(Finset.card (Inc (DomV i k)) : ℝ)*|b|))

theorem p4Q2PZ37BGV_pi {ι : Type} [Fintype ι] [DecidableEq ι] (e d : ι) (ne : e ≠ d)
    (H : G × G → G × G) (hp : MeasurePreserving H (Measure.prod DH DH) (Measure.prod DH DH)) :
    MeasurePreserving (fun (x : ι → G) t =>
      if t = e then (H (x e,x d)).1 else if t = d then (H (x e,x d)).2 else x t)
      (Measure.pi fun _ : ι => DH) (Measure.pi fun _ : ι => DH) := by
  let p := fun t => t = e ∨ t = d
  let a : Fin 2 → Subtype p := ![⟨e,Or.inl rfl⟩,⟨d,Or.inr rfl⟩]
  have bij : Function.Bijective a := by
    constructor
    · intro i j h
      have h' := congrArg Subtype.val h
      fin_cases i <;> fin_cases j
      · rfl
      · exact (ne h').elim
      · exact (ne h'.symm).elim
      · rfl
    · rintro ⟨x,h⟩
      rcases h with rfl | rfl
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
  let q := Equiv.ofBijective a bij
  let P := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => G) p
  let L := MeasurableEquiv.piCongrLeft (fun _ : Subtype p => G) q
  let B := L.symm.trans MeasurableEquiv.finTwoArrow
  let ν := Measure.pi fun _ : {t // ¬p t} => DH
  let E := P.trans (B.prodCongr (MeasurableEquiv.refl ({t // ¬p t} → G)))
  have hl := measurePreserving_piCongrLeft (fun _ : Subtype p => DH) q
  have hb := (measurePreserving_finTwoArrow DH).comp (MeasurePreserving.symm L hl)
  have he : MeasurePreserving E (Measure.pi fun _ : ι => DH) ((Measure.prod DH DH).prod ν) :=
    (hb.prod (MeasurePreserving.id ν)).comp (measurePreserving_piEquivPiSubtypeProd (fun _ : ι => DH) p)
  have li (x : Subtype p → G) (i : Fin 2) : L.symm x i = x (q i) := by
    have h := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Subtype p => G) q (L.symm x) i
    change L (L.symm x) (q i) = L.symm x i at h
    rw [L.apply_symm_apply] at h
    exact h.symm
  have ev (x : ι → G) : E x = ((x e,x d),fun t => x t.val) :=
    Prod.ext (Prod.ext (li (fun t => x t.val) 0) (li (fun t => x t.val) 1)) rfl
  have h := (MeasurePreserving.symm E he).comp ((hp.prod (MeasurePreserving.id ν)).comp he)
  convert h using 1
  funext x
  apply E.injective
  rw [Function.comp_apply,E.apply_symm_apply,Function.comp_apply,ev x,ev]
  apply Prod.ext
  · simp [Ne.symm ne]
  · funext t
    have h1 : t.val ≠ e := fun h => t.property (Or.inl h)
    have h2 : t.val ≠ d := fun h => t.property (Or.inr h)
    simp [h1,h2]

theorem p4Q2PZ37BGV_lift (D : Finset IE) (e d : IE) (he : e ∈ D) (hd : d ∈ D) (ne : e ≠ d)
    (H : G × G → G × G) (hc : Continuous H)
    (hp : MeasurePreserving H (Measure.prod DH DH) (Measure.prod DH DH)) :
    GoodV D (PairV e d H) := by
  constructor
  · apply continuous_pi
    intro t
    have h := hc.comp ((continuous_apply e : Continuous (fun x : Cfg => x e)).prodMk (continuous_apply d))
    by_cases ht : t = e
    · simpa only [if_pos ht] using h.fst
    by_cases hu : t = d
    · simpa only [if_neg ht,if_pos hu] using h.snd
    simpa only [if_neg ht,if_neg hu] using (continuous_apply t : Continuous (fun x : Cfg => x t))
  intro A
  refine ⟨_,p4Q2PZ37BGV_pi (⟨e,he⟩ : ↥D) ⟨d,hd⟩ (fun h => ne (congrArg Subtype.val h)) H hp,?_⟩
  intro x
  funext t
  by_cases ht : t ∈ D
  · simp [p4Q2PZ37AYF_patch,he,hd,ht,Subtype.ext_iff]
  · have h1 : t ≠ e := by rintro rfl; exact ht he
    have h2 : t ≠ d := by rintro rfl; exact ht hd
    simp [p4Q2PZ37AYF_patch,ht,h1,h2]

theorem p4Q2PZ37BGV_comp (D : Finset IE) (X Y : Cfg → Cfg) (hx : GoodV D X) (hy : GoodV D Y) :
    GoodV D (Y ∘ X) := by
  refine ⟨hy.1.comp hx.1,fun A => ?_⟩
  obtain ⟨S,hs,es⟩ := hx.2 A
  obtain ⟨T,ht,et⟩ := hy.2 A
  exact ⟨T ∘ S,ht.comp hs,fun x => by rw [Function.comp_apply,es,et]; rfl⟩

theorem p4Q2PZ37BGV_block (D : Finset IE) (e d : IE) (he : e ∈ D) (hd : d ∈ D) (ne : e ≠ d)
    (c : Bool) (X : Cfg → Cfg) (hx : GoodV D X) :
    let Y := PairV e d FirstV ∘ X
    let Z := PairV e d (MidV c) ∘ Y
    let T := BlockV e d c ∘ X
    GoodV D Y ∧ GoodV D Z ∧ GoodV D T ∧
      (∀ U, ∃ y, Y U = Put (X U) e y) ∧ (∀ U, ∃ y, Z U = Put (Y U) d y) ∧
      (∀ U, ∃ y, T U = Put (Z U) e y) ∧
      (∀ U, (T U e,T U d) = (InvT c (X U d),InvT c (X U e))) ∧
      ∀ U l, l ≠ e → l ≠ d → T U l = X U l := by
  intro Y Z T
  obtain ⟨ha,hb,hc,eq⟩ := p4Q2PZ37BGT_signed c
  have ci : Continuous (InvT c) := by cases c <;> simp <;> fun_prop
  have hy : GoodV D Y := p4Q2PZ37BGV_comp D _ _ hx
    (p4Q2PZ37BGV_lift D e d he hd ne FirstV (continuous_fst.mul continuous_snd |>.prodMk continuous_snd) ha)
  have hz : GoodV D Z := p4Q2PZ37BGV_comp D _ _ hy
    (p4Q2PZ37BGV_lift D e d he hd ne (MidV c)
      (continuous_fst.prodMk (ci.comp (continuous_fst.mul continuous_snd.inv))) hb)
  have ht : GoodV D T := p4Q2PZ37BGV_comp D Z (PairV e d (LastV c)) hz
    (p4Q2PZ37BGV_lift D e d he hd ne (LastV c)
      ((ci.comp ((ci.comp continuous_snd).inv.mul continuous_fst)).prodMk continuous_snd) hc)
  refine ⟨hy,hz,ht,?_,?_,?_,?_,?_⟩
  · intro U
    refine ⟨Y U e,?_⟩
    funext l
    by_cases h : l = d <;> simp [Y,h,Ne.symm ne]
  · intro U
    refine ⟨Z U d,?_⟩
    funext l
    by_cases h : l = e <;> simp [Z,h,ne,Ne.symm ne]
  · intro U
    refine ⟨T U e,?_⟩
    change PairV e d (LastV c) (Z U) = Put (Z U) e (PairV e d (LastV c) (Z U) e)
    funext l
    by_cases h : l = d <;> simp [h,Ne.symm ne]
  · intro U
    simpa [T,Function.comp,Ne.symm ne] using eq (X U e) (X U d)
  · intro U l h h'
    simp [T,h,h']


theorem p4Q2PZ37BGV_mem (i k : Ix) (ne : i ≠ k) (a : IdxU) (ha : a ∈ PairsU i k) :
    Arm a ∈ DomV i k ∧ Arm (MateU i k a) ∈ DomV i k ∧ Arm a ≠ Arm (MateU i k a) := by
  obtain ⟨_,inj,inv,_,cover,excl,_⟩ := p4Q2PZ37BGU_pairs i k ne
  refine ⟨Finset.mem_image_of_mem _ ((cover a).mpr (.inl ha)),
    Finset.mem_image_of_mem _ ((cover _).mpr (.inr (by rw [inv a]; exact ha))),?_⟩
  intro h
  exact excl a ha ((inj h) ▸ ha : MateU i k a ∈ PairsU i k)

theorem p4Q2PZ37BGV_chain (i k : Ix) (ne : i ≠ k) (s : Finset IdxU) (sub : s ⊆ PairsU i k) :
    ∃ (F : Cfg → Cfg) (X Y : IdxU → Cfg → Cfg), GoodV (DomV i k) F ∧
      (∀ U b, F U (Arm b) = if b ∈ s ∨ MateU i k b ∈ s then SwapV i k U (Arm b) else U (Arm b)) ∧
      (∀ a : IdxU, GoodV (DomV i k) (X a) ∧ GoodV (DomV i k) (Y a)) ∧
      (∀ a ∈ s, Y a = EndV i k a ∘ X a) ∧
      ∀ (f : Obs) U, f U - f (F U) = ∑ a ∈ s, (f (X a U) - f (Y a U)) := by
  obtain ⟨_,inj,inv,_,_,excl,_⟩ := p4Q2PZ37BGU_pairs i k ne
  have gid : GoodV (DomV i k) id :=
    ⟨continuous_id,fun _ => ⟨id,MeasurePreserving.id _,fun _ => rfl⟩⟩
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨id,fun _ => id,fun _ => id,gid,by simp,fun _ => ⟨gid,gid⟩,by simp,by simp⟩
  | @insert a s ha ih =>
    have mem := sub (Finset.mem_insert_self a s)
    have ss : s ⊆ PairsU i k := fun _ h => sub (Finset.mem_insert_of_mem h)
    obtain ⟨F,X,Y,hf,ev,good,step,tel⟩ := ih ss
    obtain ⟨he,hd,nd⟩ := p4Q2PZ37BGV_mem i k ne a mem
    obtain ⟨_,_,ht,_,_,_,pair,out⟩ := p4Q2PZ37BGV_block _ _ _ he hd nd (MarkU i k (Arm a).2) F hf
    let T := EndV i k a ∘ F
    let X' := fun b => if b = a then F else X b
    let Y' := fun b => if b = a then T else Y b
    have hm : MateU i k a ∉ s := fun h => excl a mem (ss h)
    refine ⟨T,X',Y',ht,?_,?_,?_,?_⟩
    · intro U b
      have eq : (T U (Arm a), T U (Arm (MateU i k a))) =
          (SwapV i k U (Arm a),SwapV i k U (Arm (MateU i k a))) := by
        refine (pair U).trans (Eq.trans ?_ (p4Q2PZ37BGU_signed i k ne a U).1.symm)
        rw [ev U a,ev U (MateU i k a),inv a,if_neg (not_or.mpr ⟨ha,hm⟩),if_neg (not_or.mpr ⟨hm,ha⟩)]
      by_cases h : b = a
      · subst b
        rw [if_pos (.inl (Finset.mem_insert_self _ _))]
        exact congrArg Prod.fst eq
      by_cases h' : b = MateU i k a
      · subst b
        rw [if_pos (.inr (by rw [inv a]; exact Finset.mem_insert_self _ _))]
        exact congrArg Prod.snd eq
      have hn : MateU i k b ≠ a := fun z => h' ((inv b).symm.trans (congrArg (MateU i k) z))
      exact (out U _ (fun z => h (inj z)) (fun z => h' (inj z))).trans
        (by simpa only [Finset.mem_insert,h,hn,false_or] using ev U b)
    · intro b
      by_cases h : b = a
      · simpa only [X',Y',if_pos h] using And.intro hf ht
      simpa only [X',Y',if_neg h] using good b
    · intro b hb
      by_cases h : b = a
      · subst b
        simp [X',Y',T]
      simpa only [X',Y',if_neg h] using step b ((Finset.mem_insert.mp hb).resolve_left h)
    · intro f U
      rw [Finset.sum_insert ha]
      have eq : (∑ b ∈ s, (f (X' b U) - f (Y' b U))) = f U - f (F U) := by
        refine Eq.trans (Finset.sum_congr rfl ?_) (tel f U).symm
        intro b hb
        have h : b ≠ a := by rintro rfl; exact ha hb
        simp [X',Y',h]
      rw [eq]
      simp only [X',Y',if_true]
      ring

theorem p4Q2PZ37BGV_cost (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ) (i k : Ix) (ne : i ≠ k) (f : Obs)
    (a : IdxU) (ha : a ∈ PairsU i k) (X : Cfg → Cfg) (hx : GoodV (DomV i k) X) :
    Mom μ (fun U => f (X U) - f (EndV i k a (X U))) ≤
      3 * ∑ t : Fin 3, 4 * RateV i k b * CostQ b μ f (LinkU i k (a,t)) := by
  obtain ⟨he,hd,nd⟩ := p4Q2PZ37BGV_mem i k ne a ha
  let e := Arm a
  let d := Arm (MateU i k a)
  let c := MarkU i k e.2
  let Y := PairV e d FirstV ∘ X
  let Z := PairV e d (MidV c) ∘ Y
  let T := EndV i k a ∘ X
  obtain ⟨hy,hz,ht,s1,s2,s3,_⟩ := p4Q2PZ37BGV_block _ e d he hd nd c X hx
  have step (l : IE) (P Q : Cfg → Cfg) (p : GoodV (DomV i k) P) (q : GoodV (DomV i k) Q)
      (h : ∀ U, ∃ y, Q U = Put (P U) l y) :
      Mom μ (fun U => f (P U) - f (Q U)) ≤ 4 * RateV i k b * CostQ b μ f l := by
    refine p4Q2PZ37BGU_step b μ hi _ f l P Q p.1 q.1 h ?_
    rintro W (rfl | rfl)
    · exact p.2
    · exact q.2
  let P : Fin 3 → Cfg → Cfg := ![X,Y,Z]
  let Q : Fin 3 → Cfg → Cfg := ![Y,Z,T]
  have cp : ∀ t, Continuous (P t) := by
    intro t
    fin_cases t
    · exact hx.1
    · exact hy.1
    · exact hz.1
  have cq : ∀ t, Continuous (Q t) := by
    intro t
    fin_cases t
    · exact hy.1
    · exact hz.1
    · exact ht.1
  have tel (U : Cfg) : f (X U) - f (T U) = ∑ t, (f (P t U) - f (Q t U)) := by
    rw [Fin.sum_univ_three]
    change f (X U) - f (T U) = f (X U) - f (Y U) + (f (Y U) - f (Z U)) + (f (Z U) - f (T U))
    ring
  refine (p4Q2PZ37BGU_path Finset.univ μ f P Q cp cq _ ((f.continuous.comp hx.1).sub
    (f.continuous.comp ht.1)) tel).trans ?_
  rw [Finset.card_univ,Fintype.card_fin,Nat.cast_ofNat]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Finset.sum_le_sum
  intro t _
  fin_cases t
  · exact step e X Y hx hy s1
  · exact step d Y Z hy hz s2
  · exact step e Z T hz ht s3

theorem p4Q2PZ37BGV_path (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ) (i k : Ix) (ne : i ≠ k) (f : Obs)
    (loc : Local FullT f) :
    Mom μ (fun U => f U - f (SwapV i k U)) ≤
      ((StepsU i k).card : ℝ) * ∑ t ∈ StepsU i k, 4 * RateV i k b * CostQ b μ f (LinkU i k t) := by
  obtain ⟨F,X,Y,hf,ev,good,step,tel⟩ := p4Q2PZ37BGV_chain i k ne (PairsU i k) (Finset.Subset.refl _)
  have eq (U : Cfg) : f (F U) = f (SwapV i k U) := by
    apply loc
    intro l hl
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hl
    rw [ev]
    have cov := (p4Q2PZ37BGU_pairs i k ne).2.2.2.2.1 a
    by_cases h : MateU i k a = a
    · rw [if_neg (fun z => (Finset.mem_filter.mp (cov.mpr z)).2 h)]
      exact ((p4Q2PZ37BGU_signed i k ne a U).2 h).symm
    rw [if_pos (cov.mp (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))]
  have m := p4Q2PZ37BGU_path (PairsU i k) μ f X Y (fun a => (good a).1.1) (fun a => (good a).2.1)
    (fun U => f U - f (F U)) (f.continuous.sub (f.continuous.comp hf.1)) (tel f)
  simp_rw [eq] at m
  refine m.trans ?_
  change _ ≤ ((PairsU i k ×ˢ (Finset.univ : Finset (Fin 3))).card : ℝ) *
    ∑ t ∈ PairsU i k ×ˢ (Finset.univ : Finset (Fin 3)), 4 * RateV i k b * CostQ b μ f (LinkU i k t)
  rw [Finset.card_product,Finset.card_univ,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat,
    Finset.sum_product,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a ha
  rw [step a ha]
  exact p4Q2PZ37BGV_cost b μ hi i k ne f a ha (X a) (good a).1


theorem p4Q2PZ37BGV_symmetry (i k : Ix) :
    ∃ ρ : Ix → Ix, Function.Involutive ρ ∧ ρ i = k ∧ ρ k = i ∧
      ∀ U l, Six (SwapV i k U) Fan Slot l = Six U Fan Slot (ρ l) := by
  let τ := Equiv.swap i.1 k.1
  let σ := Equiv.swap i.1.succ k.1.succ
  let c := decide (i.2 ≠ k.2)
  have hz : σ 0 = 0 := Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _).symm (Fin.succ_ne_zero _).symm
  have hd (d : Fin 3) : σ d.succ = (τ d).succ := by
    by_cases hi : d = i.1
    · subst d
      simp [σ,τ]
    by_cases hk : d = k.1
    · subst d
      simp [σ,τ]
    rw [show τ d = d from Equiv.swap_apply_of_ne_of_ne hi hk]
    exact Equiv.swap_apply_of_ne_of_ne (fun h => hi (Fin.succ_injective _ h))
      (fun h => hk (Fin.succ_injective _ h))
  refine ⟨FlipIx τ c,?_,?_,?_,p4Q2PZ37BGO_transform σ τ c hz hd⟩
  · rintro ⟨d,t⟩
    by_cases h : c = true <;> simp [h,τ]
  · cases hi : i.2 <;> cases hk : k.2 <;> simp [τ,c,hi,hk,Prod.ext_iff]
  · cases hi : i.2 <;> cases hk : k.2 <;> simp [τ,c,hi,hk,Prod.ext_iff]

theorem p4Q2PZ37BGV_exchange (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ) (i k : Ix) (ne : i ≠ k) :
    let f : Obs := ⟨SideE Fan Slot i k k,p4Q2PZ37BGN_side Fan Slot i k k⟩
    Mom μ (fun U => DeltaE (Six U Fan Slot) i k) ≤
      (if i.2 = k.2 then 18 else 27) *
      ∑ t ∈ StepsU i k, 4 * Real.exp ((if i.2 = k.2 then 112 else 144)*|b|) *
        CostQ b μ f (LinkU i k t) := by
  intro f
  have loc : Local FullT f := (p4Q2PZ37BGP_local (Equiv.refl IE) i k k).2.2
  obtain ⟨ρ,inv,h1,h2,ht⟩ := p4Q2PZ37BGV_symmetry i k
  have eq : (fun U => DeltaE (Six U Fan Slot) i k) = fun U => f U - f (SwapV i k U) := by
    funext U
    rw [p4Q2PZ37BGN_split Fan Slot i k U,← p4Q2PZ37BGO_reindex i k _ ρ inv h1 h2 ht U]
    rfl
  have card := (p4Q2PZ37BGU_pairs i k ne).2.2.2.2.2.2.2
  have inc := (p4Q2PZ37BGU_support i k ne (fun _ => 1) (fun _ => 1) b).2.2.1
  rw [eq]
  have z := p4Q2PZ37BGV_path b μ hi i k ne f loc
  have card' : ((StepsU i k).card : ℝ) = if i.2 = k.2 then 18 else 27 := by
    rw [card]
    split <;> norm_num
  have rate : RateV i k b = Real.exp ((if i.2 = k.2 then 112 else 144)*|b|) := by
    change Real.exp (2*((Inc (DomV i k)).card : ℝ)*|b|) = _
    rw [inc]
    split <;> norm_num
  rw [← card',← rate]
  exact z

theorem p4Q2PZ37BGV_load (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ) (i k : Ix) (ne : i ≠ k)
    (s : Finset Site) (D : Finset IE) (u : IE → ℝ) (hu : ∀ e ∈ D, 0 ≤ u e)
    (f : Site → Obs) (loc : ∀ x ∈ s, Local FullT (f x))
    (sub : ∀ x ∈ s, ∀ t ∈ StepsU i k, AtU (LinkU i k t) x ∈ D)
    (bd : ∀ x ∈ s, ∀ t ∈ StepsU i k, CostQ b μ (f x) (LinkU i k t) ≤ u (AtU (LinkU i k t) x)) :
    (∑ x ∈ s, Mom μ (fun U => f x U - f x (SwapV i k U))) ≤
      (if i.2 = k.2 then 1296 else 2916)*RateV i k b * ∑ e ∈ D, u e := by
  refine p4Q2PZ37BGU_load i k ne s D u hu _ (Real.exp_pos _).le
    (fun x t => 4 * RateV i k b * CostQ b μ (f x) (LinkU i k t)) _ sub ?_
    (fun x hx => p4Q2PZ37BGV_path b μ hi i k ne (f x) (loc x hx))
  exact fun x hx t ht => mul_le_mul_of_nonneg_left (bd x hx t ht) (by positivity)

theorem p4Q2PZ37BGV_cov (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (e : IE) (p : Ix → IP) (j : Ix → Fin 4) (chart : Chart e p j)
    (i k : Ix) (ne : i ≠ k) (ε : ℝ) (he : ε ≤ 1)
    (hi : (∫ U, WE (p i) U ∂μ) ≤ ε) (hk : (∫ U, WE (p k) U ∂μ) ≤ ε) :
    let x := WE (p i)
    let y := WE (p k)
    Mom μ (fun U => DeltaE (Six U p j) i k) ≤
      128*ε - 64*ε^2 - 16*(CrossE μ x x ε + CrossE μ y y ε + 2*CrossE μ x y ε) := by
  intro x y
  have cw (l : Ix) : Continuous (WE (p l)) := continuous_const.sub
    (p4Q2PZ37AWJ_char_cont.comp (p4Q2PZ37AYF_holonomy_cont (p l)))
  have hi' (u v : Ix) : Integrable (fun U => (WE (p u) U - ε)*(WE (p v) U - ε)) μ :=
    (((cw u).sub continuous_const).mul ((cw v).sub continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have eq : Mom μ (fun U => x U + y U - 2*ε) =
      CrossE μ x x ε + CrossE μ y y ε + 2*CrossE μ x y ε := by
    have ii : Integrable (fun U => (x U - ε)*(x U - ε) + (y U - ε)*(y U - ε)) μ :=
      (hi' i i).add (hi' k k)
    rw [← integral_add (hi' i i) (hi' k k),← integral_const_mul,
      ← integral_add ii ((hi' i k).const_mul 2)]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun U => by dsimp [x,y]; ring
  rw [← eq,le_sub_iff_add_le]
  exact (p4Q2PZ37BGU_cov μ e p j chart i k ne 0 ε he hi hk).1

theorem p4Q2PZ37BGV_odd (b : ℝ) (hb : |b| ≤ 1/6912) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ) (i k : Ix) (N : ℕ)
    (w : Cfg → ℝ) (sym : ∀ U, w (SwapV i k U) = w U)
    (meas : AEStronglyMeasurable (fun U => w U *
      (Low (Six U Fan Slot) (Six U Fan Slot k) b N - Low (Six U Fan Slot) (Six U Fan Slot i) b N)) μ) :
    let g := fun U => w U *
      (Low (Six U Fan Slot) (Six U Fan Slot k) b N - Low (Six U Fan Slot) (Six U Fan Slot i) b N)
    (∀ U, g (SwapV i k U) = -g U) ∧ (∫ U, g U ∂μ) = 0 := by
  intro g
  obtain ⟨ρ,inv,h1,h2,ht⟩ := p4Q2PZ37BGV_symmetry i k
  have pot (U : Cfg) (y : G) : Pot (Six (SwapV i k U) Fan Slot) y = Pot (Six U Fan Slot) y := by
    exact Fintype.sum_equiv (⟨ρ,ρ,inv,inv⟩ : Ix ≃ Ix) _ _ (fun l => by rw [ht]; rfl)
  have low (U : Cfg) (z : G) :
      Low (Six (SwapV i k U) Fan Slot) z b N = Low (Six U Fan Slot) z b N := by
    simp_rw [pot U]
  have anti (U : Cfg) : g (SwapV i k U) = -g U := by
    unfold g
    rw [sym,low,low,ht,ht,h1,h2]
    ring
  have mp : MeasurePreserving (SwapV i k) μ μ :=
    p4Q2PZ37BDB_invariant b hb μ hi (AxisU i k) (MarkU i k)
  have z : (∫ U, g U ∂μ) = -(∫ U, g U ∂μ) := by
    calc
      _ = ∫ U, g U ∂(μ.map (SwapV i k)) := by rw [mp.map_eq]
      _ = ∫ U, g (SwapV i k U) ∂μ := integral_map mp.measurable.aemeasurable (by rw [mp.map_eq]; exact meas)
      _ = _ := by simp_rw [anti]; rw [integral_neg]
  exact ⟨anti,by linarith only [z]⟩


theorem p4Q2PZ37BGV_average (b : ℝ) (hb : |b| ≤ 1/6912) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ) (i k : Ix)
    (w : Cfg → ℝ) (hw : Continuous w) (c r : ℝ) (bd : ∀ U, |w U - c| ≤ r) :
    let d := fun U => DeltaE (Six U Fan Slot) i k
    |∫ U, w U * d U ∂μ| ≤ r * Real.sqrt (Mom μ d) := by
  intro d
  obtain ⟨T,mp,swap⟩ := p4Q2PZ37BGO_gibbs b hb μ hi i k
  have zero : (∫ U, d U ∂μ) = 0 := (p4Q2PZ37BGN_mean μ Fan Slot i k T mp swap).2
  have cd : Continuous d := by
    unfold d
    simp_rw [p4Q2PZ37BGN_split Fan Slot i k]
    exact (p4Q2PZ37BGN_side Fan Slot i k k).sub (p4Q2PZ37BGN_side Fan Slot i k i)
  have int (u : Cfg → ℝ) (h : Continuous u) : Integrable u μ :=
    h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have shift : (∫ U, w U * d U ∂μ) = ∫ U, (w U - c) * d U ∂μ := by
    simp_rw [sub_mul]
    have iw : Integrable (fun U => w U * d U) μ := int _ (hw.mul cd)
    rw [integral_sub iw ((int _ cd).const_mul c),integral_const_mul,zero,mul_zero,sub_zero]
  have hr := (abs_nonneg _).trans (bd (fun _ => 1))
  obtain ⟨ia,ra⟩ := p4Q2PZ37BGN_rms μ d cd
  rw [shift,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have h := integral_mono (int _ (((hw.sub continuous_const).mul cd).norm)) (ia.const_mul r)
    (show ∀ U, ‖(w U - c) * d U‖ ≤ r * |d U| from fun U => by
      rw [Real.norm_eq_abs,abs_mul]; exact mul_le_mul_of_nonneg_right (bd U) (abs_nonneg _))
  rw [integral_const_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_left ra hr)

theorem p4Q2PZ37BGV_exponent (b : ℝ) (hb : |b| ≤ 1/6912) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ) (i k : Ix)
    (w : Cfg → ℝ) (hw : Continuous w) (c r : ℝ) (bd : ∀ U, |w U - c| ≤ r)
    (hr : 0 < r) (q : ℝ) (hq : Mom μ (fun U => DeltaE (Six U Fan Slot) i k) ≤ q)
    (nz : (∫ U, w U * DeltaE (Six U Fan Slot) i k ∂μ) ≠ 0) :
    -2 * Real.log r - Real.log q ≤ -Real.log ((∫ U, w U * DeltaE (Six U Fan Slot) i k ∂μ)^2) := by
  have z := (p4Q2PZ37BGV_average b hb μ hi i k w hw c r bd).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hq) hr.le)
  have qp : 0 ≤ q := le_trans (integral_nonneg (fun _ => sq_nonneg _)) hq
  have sq := pow_le_pow_left₀ (abs_nonneg _) z 2
  rw [sq_abs,mul_pow,Real.sq_sqrt qp] at sq
  have pos := lt_of_lt_of_le (sq_pos_of_ne_zero nz) sq
  have h := Real.log_le_log (sq_pos_of_ne_zero nz) sq
  have lr : Real.log (r^2) = 2 * Real.log r := by rw [Real.log_pow]; norm_num
  rw [Real.log_mul (pow_ne_zero 2 hr.ne') (right_ne_zero_of_mul pos.ne'),lr] at h
  linarith only [h]

theorem p4Q2PZ37BGV_row
    (s : Finset (Fin 3 → ℤ)) (i : (Fin 3 → ℤ)) (F : (Fin 3 → ℤ) → ℝ) (b : (Fin 3 → ℤ) → (Fin 3 → ℤ))
    (a m C : ℝ) (ha : 0 < a) (hC : 0 ≤ C)
    (β : ℝ) (hb : |β| ≤ 1/6912) (r : ℕ) (u v c : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (rate : 3*((2*m)*a) ≤ 7/23040) (pref : max (u*v) c * Real.exp ((7/23040 : ℝ)*(r : ℝ)) ≤ C)
    (mix : ∀ l ∈ s, ∃ n : ℕ, (((l 0 - i 0).natAbs : ℝ) + (l 1 - i 1).natAbs + (l 2 - i 2).natAbs) ≤ 3 * (n : ℝ) ∧ |F l| ≤ u*v ∧
      (r < n → |F l| ≤ c * Real.exp (-(7/23040 : ℝ)*((n-r : ℕ) : ℝ))))
    (μ : Measure Cfg) [IsProbabilityMeasure μ] (hi : ∀ S : Finset IE, SK β S ∘ₘ μ = μ)
    (near : ∀ l ∈ s, a < Real.exp (-(m*a) * (((l 0 - i 0).natAbs : ℝ) + (l 1 - i 1).natAbs + (l 2 - i 2).natAbs)) →
      ∃ (j k : Ix) (w : Cfg → ℝ) (z t : ℝ), Continuous w ∧ (∀ U, |w U - z| ≤ t) ∧
        t * Real.sqrt (Mom μ (fun U => DeltaE (Six U Fan Slot) j k)) ≤
          a*C*Real.exp (-(m*a)*(((l 0 - i 0).natAbs : ℝ) + (l 1 - i 1).natAbs + (l 2 - i 2).natAbs)) ∧
        (∑ p ∈ s, if b p = l then F p else 0) = ∫ U, w U * DeltaE (Six U Fan Slot) j k ∂μ)
    (far : ∀ l ∈ s, Real.exp (-(m*a) * (((l 0 - i 0).natAbs : ℝ) + (l 1 - i 1).natAbs + (l 2 - i 2).natAbs)) ≤ a → ∀ k ∈ s, b k = l ↔ k = l)
    (_stay : ∀ k ∈ s, b k ∈ s) (A : ℝ) (haA : a ≤ A) (hm : 0 < m) :
    (∑ l ∈ s, a^3 * Real.exp ((m/2*a)*(((l 0 - i 0).natAbs : ℝ) + (l 1 - i 1).natAbs + (l 2 - i 2).natAbs)) *
      |∑ k ∈ s, if b k = l then F k else 0|) ≤ a*C*(A+2/(m/2))^3 := by
  refine p4Q2PZ37BGR_row s i F b a m C ha hC β hb r u v c hu hv rate pref mix ?_ far _stay A haA hm
  intro l hl h
  obtain ⟨j,k,w,z,t,hw,bd,budget,eq⟩ := near l hl h
  have bound := (p4Q2PZ37BGV_average β hb μ hi j k w hw z t bd).trans budget
  rw [← eq] at bound
  refine ⟨1,|∑ k ∈ s, if b k = l then F k else 0| / 324,zero_le_one,?_,?_⟩
  · exact le_of_eq (by ring)
  · linarith only [bound]

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGV_pi
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGV_lift
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGV_comp
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGV_block
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGV_mem
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGV_chain
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGV_cost
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGV_path
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGV_symmetry
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGV_exchange
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGV_load
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGV_cov
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGV_odd
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGV_average
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGV_exponent
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGV_row
