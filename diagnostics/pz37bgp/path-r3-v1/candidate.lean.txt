import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralSignedAxisExchangeGibbsCovarianceV5_PZ37BGO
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
set_option maxHeartbeats 18000000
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
local instance bgpProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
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

theorem p4Q2PZ37BGP_frame (β : ℝ) (hb : |β| ≤ 1/6912)
    (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK β S ∘ₘ μ = μ) (e : IE) :
    ∃ (r : IE ≃ IE) (σ : Perm4), r RootE = e ∧
      (∀ l : IE, r l = (Position σ (fun _ => false) l.1 + e.1,σ l.2)) ∧
      MeasurePreserving (ReadAt r) μ μ ∧ MeasurePreserving (ReadAt r.symm) μ μ := by
  let σ := Equiv.swap (0 : Fin 4) e.2
  let b : Bits := fun _ => false
  let P := Position σ b
  let R : IE → IE := fun l => (P l.1 + e.1,σ l.2)
  have hp := (p4Q2PZ37BDB_geometry σ b).2.1
  have bij : Function.Bijective R := by
    constructor
    · intro u v h
      exact Prod.ext (hp.1 (add_right_cancel (congrArg Prod.fst h))) (σ.injective (congrArg Prod.snd h))
    · rintro ⟨x,d⟩
      obtain ⟨z,hz⟩ := hp.2 (x - e.1)
      exact ⟨(z,σ.symm d),Prod.ext (eq_sub_iff_add_eq.mp hz) (σ.apply_symm_apply d)⟩
  let r := Equiv.ofBijective R bij
  have h0 : P 0 = 0 := by funext j; simp [P,b]
  have root : r RootE = e := by
    change (P 0 + e.1,σ 0) = e
    rw [h0,zero_add]
    exact Prod.ext rfl (Equiv.swap_apply_left _ _)
  have hm : MeasurePreserving (ReadAt r) μ μ := by
    have h := (p4Q2PZ37BDB_invariant β hb μ hi σ b).comp
      (p4Q2PZ37BCX_invariant β hb μ hi (-e.1))
    have eq : ReadAt r = Field σ b ∘ (fun (U : Cfg) (l : IE) => U (l.1 + -(-e.1),l.2)) := by
      funext U l
      change U (P l.1 + e.1,σ l.2) = _
      simp [P,b]
    rw [eq]
    exact h
  refine ⟨r,σ,root,fun _ => rfl,hm,?_⟩
  have hc : Continuous (ReadAt r.symm) := continuous_pi fun l => continuous_apply (r.symm l)
  refine ⟨hc.measurable,?_⟩
  have eq : ReadAt r.symm ∘ ReadAt r = id := by funext U l; simp
  calc
    _ = Measure.map (ReadAt r.symm) (Measure.map (ReadAt r) μ) := by rw [hm.map_eq]
    _ = μ := by rw [Measure.map_map hc.measurable hm.measurable,eq,Measure.map_id]

theorem p4Q2PZ37BGP_exchange (β : ℝ) (hb : |β| ≤ 1/6912)
    (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK β S ∘ₘ μ = μ)
    (r : IE ≃ IE) (hr : MeasurePreserving (ReadAt r) μ μ)
    (hs : MeasurePreserving (ReadAt r.symm) μ μ) (i k : Ix) :
    ∃ T : Cfg → Cfg, MeasurePreserving T μ μ ∧
      ∀ U, SideE Fan Slot i k k (ReadAt r (T U)) = SideE Fan Slot i k i (ReadAt r U) := by
  obtain ⟨S,hS,h⟩ := p4Q2PZ37BGO_gibbs β hb μ hi i k
  refine ⟨ReadAt r.symm ∘ (S ∘ ReadAt r),hs.comp (hS.comp hr),?_⟩
  intro U
  have eq (V : Cfg) : ReadAt r (ReadAt r.symm V) = V := by funext l; simp
  exact (congrArg (SideE Fan Slot i k k) (eq (S (ReadAt r U)))).trans (h (ReadAt r U))

theorem p4Q2PZ37BGP_local (r : IE ≃ IE) (i k u : Ix) :
    (Foot r).card ≤ 18 ∧ Continuous (fun U => SideE Fan Slot i k u (ReadAt r U)) ∧
    Local (Foot r) (fun U => SideE Fan Slot i k u (ReadAt r U)) := by
  have hc : Continuous (ReadAt r) := continuous_pi fun l => continuous_apply (r l)
  have bound (L : Ix × Fin 3 → IE) : (Finset.image L Finset.univ).card ≤ 18 := by
    have h : (Finset.image L Finset.univ).card ≤ (Finset.univ : Finset (Ix × Fin 3)).card :=
      Finset.card_image_le
    exact h.trans (by norm_num [Fintype.card_prod])
  have cont (F : Cfg → ℝ) (hF : Continuous F) :
      Continuous (fun U => F (ReadAt r U)) := hF.comp hc
  have loc (L : Ix × Fin 3 → IE) (F : Cfg → ℝ)
      (hF : ∀ U V : Cfg, (∀ l : Ix, ∀ t : Fin 3, U (L (l,t)) = V (L (l,t))) → F U = F V) :
      Local (Finset.image L Finset.univ) F := by
    intro U V h
    exact hF U V fun l t => h (L (l,t)) (Finset.mem_image_of_mem L (Finset.mem_univ (l,t)))
  constructor
  · exact bound (fun a => r (Arm a))
  constructor
  · exact cont (SideE Fan Slot i k u) (p4Q2PZ37BGN_side Fan Slot i k u)
  refine loc (fun a => r (Arm a)) (fun U => SideE Fan Slot i k u (ReadAt r U)) ?_
  intro U V a
  have eq : Six (ReadAt r U) Fan Slot = Six (ReadAt r V) Fan Slot := by
    funext l
    rcases l with ⟨d,b⟩
    cases b
    · refine (p4Q2PZ37BGO_words (ReadAt r U) d).1.trans (Eq.trans ?_ (p4Q2PZ37BGO_words (ReadAt r V) d).1.symm)
      exact congrArg₂ (fun x y : G => x * y⁻¹)
        (congrArg₂ (fun x y : G => x * y⁻¹) (a (d,false) 0) (a (d,false) 1)) (a (d,false) 2)
    · refine (p4Q2PZ37BGO_words (ReadAt r U) d).2.trans (Eq.trans ?_ (p4Q2PZ37BGO_words (ReadAt r V) d).2.symm)
      exact congrArg₂ (fun x y : G => x * y)
        (congrArg₂ (fun x y : G => x⁻¹ * y⁻¹) (a (d,true) 0) (a (d,true) 1)) (a (d,true) 2)
  have same (X Y : Cfg) (he : Six X Fan Slot = Six Y Fan Slot) :
      SideE Fan Slot i k u X = SideE Fan Slot i k u Y := by
    apply Finset.sum_congr rfl
    intro l _
    exact congrArg₂ (fun g h : G => En g h) (congrFun he u) (congrFun he l)
  exact same (ReadAt r U) (ReadAt r V) eq

theorem p4Q2PZ37BGP_path (J : Finset IE) (f : Cfg → ℝ) (hl : Local J f) (U V : Cfg) :
    ∃ w : IE → ℝ, f U - f V = ∑ e ∈ J, w e ∧
      ∀ e ∈ J, ∃ S : Finset IE, S ⊆ J ∧ e ∉ S ∧
        w e = f (MixCfg U V S) - f (Put (MixCfg U V S) e (V e)) := by
  have aux (D : Finset IE) :
      ∃ w : IE → ℝ, f U - f (MixCfg U V D) = ∑ e ∈ D, w e ∧
        ∀ e ∈ D, ∃ S : Finset IE, S ⊆ D ∧ e ∉ S ∧
          w e = f (MixCfg U V S) - f (Put (MixCfg U V S) e (V e)) := by
    induction D using Finset.induction_on with
    | empty =>
      have eq : MixCfg U V ∅ = U := by funext l; simp
      refine ⟨fun _ => 0,?_,by simp⟩
      rw [eq,sub_self,Finset.sum_empty]
    | @insert e D he ih =>
      obtain ⟨w,hw,hs⟩ := ih
      let z := f (MixCfg U V D) - f (Put (MixCfg U V D) e (V e))
      have eq : MixCfg U V (insert e D) = Put (MixCfg U V D) e (V e) := by
        funext l
        by_cases h : l = e <;> simp [h]
      refine ⟨fun l => if l = e then z else w l,?_,?_⟩
      · rw [Finset.sum_insert he,if_pos rfl,eq]
        have ht : (∑ l ∈ D, if l = e then z else w l) = ∑ l ∈ D, w l :=
          Finset.sum_congr rfl fun l h => if_neg (show l ≠ e from fun a => he (a ▸ h))
        rw [ht,← hw]
        unfold z
        ring
      · intro l h
        rcases Finset.mem_insert.mp h with rfl | h
        · exact ⟨D,Finset.subset_insert _ _,he,if_pos rfl⟩
        obtain ⟨S,hS,hn,hw'⟩ := hs l h
        exact ⟨S,hS.trans (Finset.subset_insert _ _),hn,
          (if_neg (show l ≠ e from fun a => he (a ▸ h))).trans hw'⟩
  obtain ⟨w,hw,hs⟩ := aux J
  have eq : f (MixCfg U V J) = f V := hl _ _ fun l h => if_pos h
  exact ⟨w,by rw [← eq]; exact hw,hs⟩

theorem p4Q2PZ37BGP_load {ι : Type} (s : Finset ι) (D : Finset IE)
    (J : ι → Finset IE) (w : ι → IE → ℝ) (u : IE → ℝ) (K : ℝ)
    (sub : ∀ i ∈ s, J i ⊆ D)
    (cap : ∀ e ∈ D, (∑ i ∈ s, if e ∈ J i then |w i e| else 0) ≤ K * u e) :
    (∑ i ∈ s, |∑ e ∈ J i, w i e|) ≤ K * ∑ e ∈ D, u e := by
  calc
    _ ≤ ∑ i ∈ s, ∑ e ∈ D, if e ∈ J i then |w i e| else 0 := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [← Finset.sum_filter,show D.filter (fun e => e ∈ J i) = J i by
        ext e
        simp only [Finset.mem_filter]
        exact ⟨And.right,fun h => ⟨sub i hi h,h⟩⟩]
      exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by rw [Finset.sum_comm,Finset.mul_sum]; exact Finset.sum_le_sum cap

theorem p4Q2PZ37BGP_entropy (J : Finset IE) (f : Cfg → ℝ) (hl : Local J f)
    (U V : Cfg) (a E S C u : ℝ) (ha : 0 < a) (hc : 0 ≤ C) (hu : 0 ≤ u)
    (count : (J.card : ℝ) ≤ Real.exp S) (gap : S - Real.log a ≤ E)
    (step : ∀ e ∈ J, ∀ D : Finset IE, D ⊆ J → e ∉ D →
      |f (MixCfg U V D) - f (Put (MixCfg U V D) e (V e))| ≤ Real.exp (-E)*(C*u)) :
    |f U - f V| ≤ a*C*u := by
  obtain ⟨w,hw,hs⟩ := p4Q2PZ37BGP_path J f hl U V
  rw [hw]
  refine p4Q2PZ37BGF_entropy J w a E S C u ha hc hu count gap ?_
  intro e he
  obtain ⟨D,hd,hn,eq⟩ := hs e he
  rw [eq]
  exact step e he D hd hn

theorem p4Q2PZ37BGP_compare (μ : Measure Cfg) [IsProbabilityMeasure μ] (f : Obs)
    (S : Cfg → Cfg) (hs : MeasurePreserving S μ μ) :
    Mom μ (fun U => f U - f (S U)) / 2 ≤
      2 * ‖I2[μ] f - (∫ U, I2[μ] f U ∂μ) • I2[μ] 1‖^2 := by
  let c := ∫ U, I2[μ] f U ∂μ
  let z : Obs := f - c • 1
  have hz (U : Cfg) : z U = f U - c := by simp [z]
  have hq : CrossE μ f f c = ‖I2[μ] f - c • I2[μ] 1‖^2 := by
    have h : I2[μ] z = I2[μ] f - c • I2[μ] 1 := by simp only [z,map_sub,map_smul]
    rw [← h,p4Q2PZ37BCA_square]
    apply integral_congr_ae
    filter_upwards with U
    change (f U - c)*(f U - c) = z U * z U
    rw [hz]
  let g := fun U => f (S U)
  have hv := p4Q2PZ37BGO_variance μ f g f.continuous S hs (fun _ => rfl) c
  let q := fun U => (f U - c)*(f U - c)
  have hc : Continuous q := (f.continuous.sub continuous_const).mul (f.continuous.sub continuous_const)
  have qi := hc.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  let Qc : Obs := ⟨q,hc⟩
  have ri : Integrable (fun U => q (S U)) μ := by
    refine Integrable.mono' (integrable_const ‖Qc‖)
      (hc.measurable.comp hs.measurable).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun U => Qc.norm_coe_le_norm (S U)
  have h : Mom μ (fun U => f U - f (S U)) ≤
      ∫ U, 2 * (q U + q (S U)) ∂μ := by
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      ((qi.add ri).const_mul 2) ?_
    filter_upwards with U
    change (f U - f (S U))^2 ≤ 2 * (q U + q (S U))
    unfold q
    nlinarith only [sq_nonneg (f U + f (S U) - 2*c)]
  rw [integral_const_mul,integral_add qi ri] at h
  change Mom μ (fun U => f U - f (S U)) ≤ 2 * (CrossE μ f f c + CrossE μ g g c) at h
  rw [← hv,hq] at h
  change _ ≤ 2 * ‖I2[μ] f - c • I2[μ] 1‖^2
  linarith only [h]

theorem p4Q2PZ37BGP_domain {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : NNReal → E →L[ℝ] E) (x : E) (C : ℝ)
    (hz : T 0 = 1)
    (hl : ∀ s t : NNReal, ‖T s x - T t x‖ ≤ C * ‖(s : ℝ) - (t : ℝ)‖) :
    BddAbove (Set.range fun n : ℕ => Q(T,x,n)) := by
  refine ⟨‖x‖ * C,?_⟩
  rintro _ ⟨n,rfl⟩
  have hd : 0 < DT(n) := by positivity
  have h := hl 0 (Real.toNNReal DT(n))
  rw [hz,ContinuousLinearMap.one_apply,NNReal.coe_zero,zero_sub,norm_neg,
    Real.coe_toNNReal _ hd.le,Real.norm_of_nonneg hd.le] at h
  apply (inv_mul_le_iff₀ hd).2
  exact ((le_abs_self _).trans (abs_real_inner_le_norm x _)).trans
    ((mul_le_mul_of_nonneg_left h (norm_nonneg x)).trans_eq (by ring))

theorem p4Q2PZ37BGP_heat (beta : ℝ) (hb : |beta| ≤ 1/6912) :
    ∃ (μ : Measure Cfg) (_hp : IsProbabilityMeasure μ) (D : Subalgebra ℝ Obs) (T : NNReal → Hil[μ] →L[ℝ] Hil[μ]),
      (∀ S : Finset IE, p4Q2PZ37AYY_singleKernel beta S ∘ₘ μ = μ) ∧
      (∀ f : Obs, f ∈ D ↔ ∃ F : Finset IE, Local F f) ∧ DenseRange (fun f : D => I2[μ] f.val) ∧ (∀ t, ‖T t‖ ≤ 1) ∧ T 0 = 1 ∧ (∀ s t, T (s+t) = T s * T t) ∧
      (∀ (J : Finset IE) (f : D), Local J f.val → ∀ s t : NNReal, ‖T s (I2[μ] f.val) - T t (I2[μ] f.val)‖ ≤ (J.card : ℝ) * (2 * ‖I2[μ] f.val‖) * ‖(s : ℝ) - (t : ℝ)‖) ∧
      (∀ x : Hil[μ], Continuous (fun t => T t x)) ∧
      (∀ (t : NNReal) (f g : D) (S : ℕ → Finset IE) (A : ℕ → Cfg), (∀ U : Finset IE, ∀ᶠ n in atTop, U ⊆ S n) →
        Tendsto (fun n => Pair beta t (S n) (A n) f.val g.val) atTop (𝓝 ⟪I2[μ] g.val,T t (I2[μ] f.val)⟫_ℝ)) ∧
      (∀ t, T t (I2[μ] 1) = I2[μ] 1) ∧ (∀ t, (T t).adjoint = T t) ∧
      ∀ (J : Finset IE) (f : Obs), Local J f →
        BddAbove (Set.range fun n : ℕ => Q(T,I2[μ] f,n)) ∧
        ∀ S : Cfg → Cfg, MeasurePreserving S μ μ →
          Mom μ (fun U => f U - f (S U)) / 2 ≤ (192/95)*Heat(T,I2[μ] f) := by
  obtain ⟨μ,hp,D,T,hi,hd,de,hn,hz,ha,hl,hc,ht,ho,hadj,_,_,_,_,_,_,
    V,_,hv,_,_,_,_,_,_,hpoin⟩ := p4Q2PZ37BCK_dirichlet beta hb
  letI : IsProbabilityMeasure μ := hp
  refine ⟨μ,hp,D,T,hi,hd,de,hn,hz,ha,hl,hc,ht,ho,hadj,?_⟩
  intro J f hf
  let g : D := ⟨f,(hd f).2 ⟨J,hf⟩⟩
  have bd := p4Q2PZ37BGP_domain T (I2[μ] f) _ hz (hl J g hf)
  refine ⟨bd,?_⟩
  intro S hs
  have h := (hpoin (I2[μ] f) ((hv _).2 bd)).2
  exact (p4Q2PZ37BGP_compare μ f S hs).trans
    ((mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring))

theorem p4Q2PZ37BGP_row
    (s : Finset (Fin 3 → ℤ)) (i : (Fin 3 → ℤ)) (F : (Fin 3 → ℤ) → ℝ) (b : (Fin 3 → ℤ) → (Fin 3 → ℤ))
    (a m C : ℝ) (ha : 0 < a) (hC : 0 ≤ C)
    (β : ℝ) (hb : |β| ≤ 1/6912) (r : ℕ) (u v c : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (rate : 3*((2*m)*a) ≤ 7/23040) (pref : max (u*v) c * Real.exp ((7/23040 : ℝ)*(r : ℝ)) ≤ C)
    (mix : ∀ l ∈ s, ∃ n : ℕ, (((l 0 - i 0).natAbs : ℝ) + (l 1 - i 1).natAbs + (l 2 - i 2).natAbs) ≤ 3 * (n : ℝ) ∧ |F l| ≤ u*v ∧
      (r < n → |F l| ≤ c * Real.exp (-(7/23040 : ℝ)*((n-r : ℕ) : ℝ))))
    (near : ∀ l ∈ s, a < Real.exp (-(m*a) * (((l 0 - i 0).natAbs : ℝ) + (l 1 - i 1).natAbs + (l 2 - i 2).natAbs)) →
      ∃ (J : Finset IE) (f : Cfg → ℝ) (U V : Cfg) (E H : ℝ),
        Local J f ∧ (∑ k ∈ s, if b k = l then F k else 0) = f U - f V ∧
        (J.card : ℝ) ≤ Real.exp H ∧ H - Real.log a ≤ E ∧
        ∀ e ∈ J, ∀ D : Finset IE, D ⊆ J → e ∉ D →
          |f (MixCfg U V D) - f (Put (MixCfg U V D) e (V e))| ≤
            Real.exp (-E)*(C*Real.exp (-(m*a)*(((l 0 - i 0).natAbs : ℝ) + (l 1 - i 1).natAbs + (l 2 - i 2).natAbs))))
    (far : ∀ l ∈ s, Real.exp (-(m*a) * (((l 0 - i 0).natAbs : ℝ) + (l 1 - i 1).natAbs + (l 2 - i 2).natAbs)) ≤ a → ∀ k ∈ s, b k = l ↔ k = l)
    (stay : ∀ k ∈ s, b k ∈ s) (A : ℝ) (haA : a ≤ A) (hm : 0 < m) :
    a^3 * |∑ k ∈ s, F k| ≤ a*C*(A+2/m)^3 := by
  rw [p4Q2PZ37BGF_balance s F b stay]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity : 0 ≤ a^3)).trans ?_
  rw [Finset.mul_sum]
  refine p4Q2PZ37BGC_row s a A m ha haA hm i _ (a*C) (mul_nonneg ha.le hC) ?_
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
    · obtain ⟨J,f,U,V,E,H,hj,eq,count,gap,step⟩ := near l hl h
      rw [eq]
      exact p4Q2PZ37BGP_entropy J f hj U V a E H C _ ha hC (Real.exp_pos _).le count gap step
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ a^3)).trans_eq (by ring)

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGP_frame
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGP_exchange
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGP_local
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGP_path
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGP_load
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGP_entropy
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGP_compare
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGP_domain
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGP_heat
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGP_row
