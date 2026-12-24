import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralSignedWilsonCovarianceV5_PZ37BGN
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

theorem p4Q2PZ37BGO_chart : Chart RootE Fan Slot := by
  have edge (i : Ix) : IR (Fan i) (Slot i) = RootE := by
    rcases i with ⟨d,b⟩
    cases b
    · rfl
    · change (-Un d.succ + Un d.succ,(0 : Fin 4)) = RootE
      rw [neg_add_cancel]
  have inj : Function.Injective Fan := by
    intro i k h
    have h1 : i.1.succ = k.1.succ := congrArg (fun p : IP => p.2.1.2) h
    have h2 : Slot i = Slot k := by
      apply p4Q2PZ37BGL_boundary (Fan k)
      exact (congrArg (fun p : IP => IR p (Slot i)) h.symm).trans
        ((edge i).trans (edge k).symm)
    refine Prod.ext (Fin.succ_injective _ h1) ?_
    cases hi : i.2 <;> cases hk : k.2 <;> first | rfl | simp [hi,hk] at h2
  refine ⟨inj,?_,funext edge⟩
  obtain ⟨p,j,hp,hj,_⟩ := p4Q2PZ37BGL_chart RootE
  apply Finset.eq_of_subset_of_card_le
  · intro q hq
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hq
    exact (p4Q2PZ37AYE_incident_mem _ _).mpr ⟨RootE,Finset.mem_singleton_self _,Slot i,edge i⟩
  · rw [← hj,Finset.card_image_of_injective _ hp,Finset.card_image_of_injective _ inj]

theorem p4Q2PZ37BGO_words (U : Cfg) (d : Fin 3) :
    Six U Fan Slot (d,false) =
      U (Un 0,d.succ) * (U (Un d.succ,0))⁻¹ * (U (0,d.succ))⁻¹ ∧
    Six U Fan Slot (d,true) =
      (U (-Un d.succ + Un 0,d.succ))⁻¹ * (U (-Un d.succ,0))⁻¹ * U (-Un d.succ,d.succ) := by
  constructor
  · change U ((0 : Site) + Un 0,d.succ) * (U ((0 : Site) + Un d.succ,0))⁻¹ *
      (U (0,d.succ))⁻¹ = _
    rw [zero_add,zero_add]
  · rfl

theorem p4Q2PZ37BGO_transform (σ : Perm4) (τ : Equiv.Perm (Fin 3)) (c : Bool)
    (hz : σ 0 = 0) (hd : ∀ d, σ (Fin.succ d) = Fin.succ (τ d)) (U : Cfg) (i : Ix) :
    Six (Field σ (Flag c) U) Fan Slot i = Six U Fan Slot (FlipIx τ c i) := by
  let P := Position σ (Flag c)
  let F := Field σ (Flag c) U
  have step (x : Site) (d : Fin 4) : P (x + Un d) =
      P x + (if Flag c d = true then -Un (σ d) else Un (σ d)) :=
    (p4Q2PZ37BDB_geometry σ (Flag c)).2.2.2 x d
  have zero : P 0 = 0 := by
    funext t
    simp [P]
  have base (x : Site) : F (x,0) = U (P x,0) := by
    simp [F,P,hz]
  have root (x : Site) : P (x + Un 0) = P x + Un 0 := by
    simpa [hz] using step x 0
  have one : P (Un 0) = Un 0 := by simpa [zero] using root 0
  rcases i with ⟨d,b⟩
  have nd : d.succ ≠ 0 := Fin.succ_ne_zero _
  cases c
  · have link (x : Site) : F (x,d.succ) = U (P x,(τ d).succ) := by
      simp [F,P,hd]
    have pos : P (Un d.succ) = Un (τ d).succ := by
      simpa [zero,hd] using step 0 d.succ
    have neg : P (-Un d.succ) = -Un (τ d).succ := by
      have h := step (-Un d.succ) d.succ
      rw [neg_add_cancel,zero,hd,if_neg (show ¬ Flag false d.succ = true by simp)] at h
      exact eq_neg_of_add_eq_zero_left h.symm
    cases b
    · change Six F Fan Slot (d,false) = Six U Fan Slot (τ d,false)
      rw [(p4Q2PZ37BGO_words F d).1,(p4Q2PZ37BGO_words U (τ d)).1,link,base,link,one,pos,zero]
    · change Six F Fan Slot (d,true) = Six U Fan Slot (τ d,true)
      rw [(p4Q2PZ37BGO_words F d).2,(p4Q2PZ37BGO_words U (τ d)).2,link,base,link,root,neg]
  · have link (x : Site) : F (x,d.succ) = (U (P x + -Un (τ d).succ,(τ d).succ))⁻¹ := by
      simp [F,P,hd,nd]
    have pos : P (Un d.succ) = -Un (τ d).succ := by
      simpa [zero,hd,nd] using step 0 d.succ
    have neg : P (-Un d.succ) = Un (τ d).succ := by
      have h := step (-Un d.succ) d.succ
      rw [neg_add_cancel,zero,hd,if_pos (show Flag true d.succ = true by simp [nd])] at h
      exact sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact h.symm)
    cases b
    · change Six F Fan Slot (d,false) = Six U Fan Slot (τ d,true)
      rw [(p4Q2PZ37BGO_words F d).1,(p4Q2PZ37BGO_words U (τ d)).2,link,base,link,one,pos,zero,
        zero_add,inv_inv,add_comm (Un 0)]
    · change Six F Fan Slot (d,true) = Six U Fan Slot (τ d,false)
      rw [(p4Q2PZ37BGO_words F d).2,(p4Q2PZ37BGO_words U (τ d)).1,link,base,link,root,neg,
        add_right_comm (Un (τ d).succ) (Un 0),add_neg_cancel,zero_add,inv_inv]

theorem p4Q2PZ37BGO_exchange (i k : Ix) :
    ∃ (σ : Perm4) (b : Bits) (ρ : Ix → Ix), Function.Involutive ρ ∧ ρ i = k ∧ ρ k = i ∧
      Move σ b RootE = RootE ∧
      ∀ (U : Cfg) (l : Ix), Six (Field σ b U) Fan Slot l = Six U Fan Slot (ρ l) := by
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
  refine ⟨σ,Flag c,FlipIx τ c,?_,?_,?_,?_,p4Q2PZ37BGO_transform σ τ c hz hd⟩
  · rintro ⟨d,t⟩
    by_cases h : c = true <;> simp [h,τ]
  · cases hi : i.2 <;> cases hk : k.2 <;> simp [τ,c,hi,hk,Prod.ext_iff]
  · cases hi : i.2 <;> cases hk : k.2 <;> simp [τ,c,hi,hk,Prod.ext_iff]
  · have h : Position σ (Flag c) 0 = 0 := by funext d; simp
    change (Position σ (Flag c) 0 + Offset σ (Flag c) 0,σ 0) = RootE
    rw [h]
    simp [hz]

theorem p4Q2PZ37BGO_reindex (i k : Ix) (T : Cfg → Cfg) (ρ : Ix → Ix)
    (inv : Function.Involutive ρ) (hi : ρ i = k) (hk : ρ k = i)
    (ht : ∀ U l, Six (T U) Fan Slot l = Six U Fan Slot (ρ l)) (U : Cfg) :
    SideE Fan Slot i k k (T U) = SideE Fan Slot i k i U := by
  let s := (Finset.univ.erase i).erase k
  have mem (l : Ix) (hl : l ∈ s) : ρ l ∈ s := by
    simp only [s,Finset.mem_erase,Finset.mem_univ,and_true] at hl ⊢
    exact ⟨fun h => hl.2 (inv.injective (h.trans hi.symm)),
      fun h => hl.1 (inv.injective (h.trans hk.symm))⟩
  refine Finset.sum_bij (fun l _ => ρ l) mem (fun _ _ _ _ h => inv.injective h)
    (fun l hl => ⟨ρ l,mem l hl,inv l⟩) ?_
  intro l _
  exact congrArg₂ (fun g h : G => En g h)
    ((ht U k).trans (congrArg (Six U Fan Slot) hk)) (ht U l)

theorem p4Q2PZ37BGO_weight (i k : Ix) :
    ∃ T : Cfg → Cfg, (∀ U, SideE Fan Slot i k k (T U) = SideE Fan Slot i k i U) ∧
      ∀ (β : ℝ) (U : Cfg), IW β {RootE} (T U) = IW β {RootE} U := by
  obtain ⟨σ,b,ρ,inv,hi,hk,he,ht⟩ := p4Q2PZ37BGO_exchange i k
  refine ⟨Field σ b,p4Q2PZ37BGO_reindex i k (Field σ b) ρ inv hi hk ht,?_⟩
  intro β U
  have ha : Area σ b {RootE} = {RootE} := by
    change Finset.image (Move σ b) ({RootE} : Finset IE) = {RootE}
    rw [Finset.image_singleton]
    exact congrArg (fun e : IE => ({e} : Finset IE)) he
  exact (p4Q2PZ37BDB_action β {RootE} σ b U).trans (congrArg (fun D => IW β D U) ha)

theorem p4Q2PZ37BGO_gibbs (β : ℝ) (hb : |β| ≤ 1/6912)
    (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK β S ∘ₘ μ = μ) (i k : Ix) :
    ∃ T : Cfg → Cfg, MeasurePreserving T μ μ ∧
      ∀ U, SideE Fan Slot i k k (T U) = SideE Fan Slot i k i U := by
  obtain ⟨σ,b,ρ,inv,h1,h2,_,ht⟩ := p4Q2PZ37BGO_exchange i k
  exact ⟨Field σ b,p4Q2PZ37BDB_invariant β hb μ hi σ b,
    p4Q2PZ37BGO_reindex i k (Field σ b) ρ inv h1 h2 ht⟩

theorem p4Q2PZ37BGO_variance (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (f g : Cfg → ℝ) (hf : Continuous f) (T : Cfg → Cfg) (ht : MeasurePreserving T μ μ)
    (swap : ∀ U, f (T U) = g U) (c : ℝ) :
    CrossE μ f f c = CrossE μ g g c := by
  let q := fun U => (f U - c)*(f U - c)
  have hc : Continuous q := (hf.sub continuous_const).mul (hf.sub continuous_const)
  calc
    _ = ∫ U, q U ∂(Measure.map T μ) := by rw [ht.map_eq]
    _ = ∫ U, q (T U) ∂μ := integral_map ht.measurable.aemeasurable hc.measurable.aestronglyMeasurable
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall fun U =>
      congrArg (fun z : ℝ => (z-c)*(z-c)) (swap U))

theorem p4Q2PZ37BGO_dirichlet (β : ℝ) (hb : |β| ≤ 1/6912)
    (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK β S ∘ₘ μ = μ) (i k : Ix) (c : ℝ) :
    let f := SideE Fan Slot i k k
    let g := SideE Fan Slot i k i
    (∫ U, f U ∂μ) = (∫ U, g U ∂μ) ∧
    (∫ U, DeltaE (Six U Fan Slot) i k ∂μ) = 0 ∧
    CrossE μ f f c = CrossE μ g g c ∧
    Mom μ (fun U => DeltaE (Six U Fan Slot) i k) =
      2 * (CrossE μ f f c - CrossE μ f g c) := by
  intro f g
  obtain ⟨T,ht,hs⟩ := p4Q2PZ37BGO_gibbs β hb μ hi i k
  obtain ⟨h1,h2⟩ := p4Q2PZ37BGN_mean μ Fan Slot i k T ht hs
  have he := p4Q2PZ37BGO_variance μ f g (p4Q2PZ37BGN_side Fan Slot i k k) T ht hs c
  refine ⟨h1,h2,he,?_⟩
  refine (p4Q2PZ37BGN_identity μ Fan Slot i k c).trans ?_
  change CrossE μ f f c + CrossE μ g g c - 2 * CrossE μ f g c = _
  rw [← he]
  ring

theorem p4Q2PZ37BGO_response (β : ℝ) (hb : |β| ≤ 1/6912)
    (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK β S ∘ₘ μ = μ) (i k : Ix) (ne : i ≠ k) (c : ℝ) :
    let f := SideE Fan Slot i k k
    let g := SideE Fan Slot i k i
    (∫ U, |DiffK RootE Fan β i k U| ∂μ) ≤
      2 * |β| * Real.sqrt (2 * (CrossE μ f f c - CrossE μ f g c)) := by
  intro f g
  exact (p4Q2PZ37BGN_response μ RootE Fan Slot p4Q2PZ37BGO_chart β i k ne).trans_eq
    (congrArg (fun z : ℝ => 2 * |β| * Real.sqrt z)
      (p4Q2PZ37BGO_dirichlet β hb μ hi i k c).2.2.2)

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGO_chart
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGO_words
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGO_transform
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGO_exchange
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGO_reindex
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGO_weight
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGO_gibbs
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGO_variance
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGO_dirichlet
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGO_response
