import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeIntegerLatticeTranslationV5_PZ37BCX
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
import Mathlib.Tactic

namespace MGAP4D.MathlibAnalytic
open MeasureTheory ProbabilityTheory InformationTheory Filter Set
open scoped Classical BigOperators Topology ENNReal ProbabilityTheory InnerProductSpace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option synthInstance.maxHeartbeats 600000
set_option maxRecDepth 6000

local notation "G" => Matrix.specialUnitaryGroup (Fin 2) ℂ
local notation "IE" => IntegerHypercubicEdge
local notation "Cfg" => (IE → G)
local notation "Single" => p4Q2PZ37AYY_single
local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2
local instance bcyProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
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

local notation "NN" => p4Q2PZ37BAA_nonnegative

local notation "L" => (fun μ : Measure Cfg => Lp ℝ (1 : ℝ≥0∞) μ)
local notation "Ent" => p4Q2PZ37AZY_entropy
local notation "Psi" => (fun x : ℝ => x * Real.log x - x + 1)
local notation "Tilt" => (fun (μ : Measure Cfg) (f : Cfg → ℝ) (a : ℝ) (X : Cfg) =>
  1 + (f X - (∫ Y, f Y ∂μ))/(2*a))
local notation "Cost" => (fun (μ : Measure Cfg) (f : Cfg → ℝ) (a : ℝ) =>
  ∫ X, Psi (Tilt μ f a X) ∂μ)
local notation "Amp" => (fun (J F : Finset IE) (a b h : ℝ) =>
  2*a*b*((1 + 4*(Finset.card F : ℝ))*Real.sqrt (2*h) + (Finset.card J : ℝ)/9))


local notation "RG(" T "," x "," y ")" =>
  (Tendsto (fun h : ℝ => h⁻¹ • (T (Real.toNNReal h) x - x)) (𝓝[>] (0 : ℝ)) (𝓝 y))

local notation "DT(" n ")" => ((1/2 : ℝ) ^ (n : ℕ))
local notation "Q(" T "," x "," n ")" =>
  (DT(n)⁻¹ * ⟪x,x - T (Real.toNNReal DT(n)) x⟫_ℝ)
local notation "En(" T "," x ")" => (⨆ n : ℕ, Q(T,x,n))

local notation "Phi" => (fun x : ℝ => x * Real.log x)
local notation "Rate(" t ")" => (Real.exp (-(7/20 : ℝ)*(t : ℝ)))
local notation "Hx(" μ "," x "," y ")" =>
  (⟪y,x⟫_ℝ - Phi ⟪I2[μ] 1,x⟫_ℝ)

local notation "Abs" => p4Q2PZ37BAX_absL2
local notation "R" => p4Q2PZ37AZF_refresh
local notation "qβ" => p4Q2PZ37AYV_rate


local notation "Site" => IntegerHypercubicVertex
local notation "Link" => (IE × Bool)
local notation "Walk" => List Link
local notation "Tip" => (fun e : IE => integerHypercubicShift (Prod.fst e) (Prod.snd e))
local notation "Src" => (fun s : Link => ite (Prod.snd s = true) (Prod.fst (Prod.fst s)) (Tip (Prod.fst s)))
local notation "Dst" => (fun s : Link => ite (Prod.snd s = true) (Tip (Prod.fst s)) (Prod.fst (Prod.fst s)))
local notation "Val" => (fun (U : Cfg) (s : Link) => ite (Prod.snd s = true) (U (Prod.fst s)) ((U (Prod.fst s))⁻¹))
local notation "Gauge" => (fun (h : Site → G) (U : Cfg) (e : IE) => h (Prod.fst e) * U e * (h (Tip e))⁻¹)
local notation "Joins" => (fun (p : Walk) (a b : Site) =>
  List.foldr (fun (s : Link) (k : Site → Prop) (v : Site) => v = Src s ∧ k (Dst s))
    (fun v => v = b) p a)
local notation "Hol" => (fun (U : Cfg) (p : Walk) => List.prod (List.map (Val U) p))
local notation "chi" => p4Q2PZ35C_originalOneLinkCharacter
local notation "W" => (fun (p : Walk) (U : Cfg) => chi (Hol U p))
local notation "Supp" => (fun p : Walk => List.toFinset (List.map Prod.fst p))
local notation "IR" => integerHypercubicPlaquetteBoundaryEdge
local notation "Face" => (fun p : IntegerHypercubicPlaquette =>
  ([(IR p 0,true),(IR p 1,true),(IR p 2,false),(IR p 3,false)] : Walk))


local notation "DH" => p4Q2PZ37AYF_haar
local notation "Patch" => p4Q2PZ37AYF_patch
local notation "Av" => p4Q2PZ37AYF_average
local notation "Wt" => p4Q2PZ37AYF_weight
local notation "CondD" => p4Q2PZ37AYF_conditional
local notation "ActD" => (fun (D : Finset IE) (h : Site → G) (x : D → G) (e : D) =>
  h (Prod.fst (Subtype.val e)) * x e * (h (Tip (Subtype.val e)))⁻¹)
local instance : IsProbabilityMeasure (normalizedCompactHaar G) :=
  normalizedCompactHaar_isProbabilityMeasure G

local notation "PB" => (fun (h : Site → G) (f : Obs) =>
  (ContinuousMap.mk (fun U => f (Gauge h U)) (Continuous.comp (ContinuousMap.continuous f) (p4Q2PZ37BCP_cont h)) : Obs))
local notation "Pull" => (fun (h : Site → G) {μ ν : Measure Cfg}
    (m : MeasurePreserving (Gauge h) μ ν) =>
  (Lp.compMeasurePreservingₗᵢ ℝ (Gauge h) m : Hil[ν] →ₗᵢ[ℝ] Hil[μ]))
local notation "RefL" => p4Q2PZ37AZS_refreshL2
local notation "RefC" => p4Q2PZ37AZS_refreshMap
local notation "Gen" => p4Q2PZ37AZU_generator

local notation "Pone" => (fun (h : Site → G) {μ : Measure Cfg}
    (m : MeasurePreserving (Gauge h) μ μ) =>
  (Lp.compMeasurePreservingₗᵢ ℝ (Gauge h) m : L μ →ₗᵢ[ℝ] L μ))

local notation "SqFace" => ((0, ⟨(0,1), by decide⟩) : IntegerHypercubicPlaquette)
local notation "LoopF" => W (Face SqFace)

local notation "Cent(" μ ")" => (fun U : Cfg => LoopF U - (∫ X, LoopF X ∂μ))

local notation "ClosedW" => {p : Walk // ∃ a : Site, Joins p a a}
local notation "Coord" => (fun p : ClosedW => (ContinuousMap.mk (W (Subtype.val p))
  (And.left (p4Q2PZ37BCO_observable (Subtype.val p))) : Obs))
local notation "WA" => (Algebra.adjoin ℝ (Set.range Coord) : Subalgebra ℝ Obs)
set_option quotPrecheck false
local notation "SameW" => (fun U V : Cfg => ∀ p : ClosedW, Coord p U = Coord p V)
local notation "Separ" => (∀ U V : Cfg, SameW U V → ∃ h : Site → G, Gauge h U = V)
local notation "InvObs" => {f : Obs | ∀ (h : Site → G) (U : Cfg), f (Gauge h U) = f U}
set_option quotPrecheck true
local notation "SG" => (Site → G)
local notation "HaarS" => (normalizedCompactHaar SG)
local instance : IsProbabilityMeasure HaarS := normalizedCompactHaar_isProbabilityMeasure SG
local notation "AvgS" => (fun f : Obs => ∫ h : SG, PB h f ∂HaarS)

local notation "Result(" μ "," K ")" =>
  (closure (I2[μ] '' InvObs) = (K : Set Hil[μ]) ∧
    closure (I2[μ] '' (WA : Set Obs)) ⊆ (K : Set Hil[μ]) ∧
    (Separ → closure (I2[μ] '' (WA : Set Obs)) = (K : Set Hil[μ])))

local notation "IP" => IntegerHypercubicPlaquette
local notation "Inc" => p4Q2PZ37AYE_incident
local notation "ShiftE" => (fun (a : Site) (e : IE) => ((Prod.fst e + a, Prod.snd e) : IE))
local notation "ShiftP" => (fun (a : Site) (p : IP) => ((Prod.fst p + a, Prod.snd p) : IP))
local notation "Tr" => (fun (a : Site) (U : Cfg) (e : IE) => U (ShiftE (-a) e))
local notation "Region" => (fun (a : Site) (D : Finset IE) => Finset.image (ShiftE a) D)
local notation "Haar" => normalizedCompactHaar G
local notation "Idx" => (fun (a : Site) (D : Finset IE) (e : D) =>
  (Subtype.mk (ShiftE a (Subtype.val e)) (Finset.mem_image_of_mem (ShiftE a) (Subtype.property e)) : Subtype (fun u : IE => u ∈ Region a D)))

local notation "Tpb" => (fun (h : Site) (f : Obs) =>
  (ContinuousMap.mk (fun U => f (Tr h U)) (Continuous.comp (ContinuousMap.continuous f) (And.left (p4Q2PZ37BCX_shift h))) : Obs))
local notation "Vtr" => (fun (h : Site) {μ ν : Measure Cfg}
    (m : MeasurePreserving (Tr h) μ ν) =>
  (Lp.compMeasurePreservingₗᵢ ℝ (Tr h) m : Hil[ν] →ₗᵢ[ℝ] Hil[μ]))
theorem p4Q2PZ37BCY_pull (h : Site) {μ ν : Measure Cfg}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (m : MeasurePreserving (Tr h) μ ν) (f : Obs) :
    Vtr h m (I2[ν] f) = I2[μ] (Tpb h f) := by
  apply Lp.ext
  have a := ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) (μ := ν) (𝕜 := ℝ) f
  filter_upwards [Lp.coeFn_compMeasurePreserving (I2[ν] f) m,
    m.quasiMeasurePreserving.ae_eq a,
    ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) (μ := μ) (𝕜 := ℝ) (Tpb h f)]
    with X hx hy hz
  exact hx.trans (hy.trans hz.symm)

theorem p4Q2PZ37BCY_inverse (μ : Measure Cfg)
    (hg : ∀ h : Site, MeasurePreserving (Tr h) μ μ)
    (h : Site) (x : Hil[μ]) :
    Vtr h (hg h) (Vtr (-h) (hg (-h)) x) = x := by
  have a := Lp.coeFn_compMeasurePreserving x (hg (-h))
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving (Vtr (-h) (hg (-h)) x) (hg h),
    (hg h).quasiMeasurePreserving.ae_eq a] with X hx hy
  have eq : Tr (-h) (Tr h X) = X := by
    funext e
    apply congrArg X
    change ShiftE (-h) (ShiftE (-(-h)) e) = e
    rw [neg_neg, (p4Q2PZ37BCX_shift h).2.2.2.1]
  exact hx.trans (hy.trans (congrArg (fun Y => x Y) eq))

theorem p4Q2PZ37BCY_refresh (b : ℝ) (S : Finset IE) (e : S)
    (h : Site) (A : Cfg) (x : Hil[Single b (Region h S) (Tr h A)]) :
    Vtr h (p4Q2PZ37BCX_finite b S h A) (RefL b {(Idx h S e).val} (Region h S) (Finset.singleton_subset_iff.mpr (Idx h S e).property) (Tr h A) x) =
    RefL b {e.val} S (Finset.singleton_subset_iff.mpr e.property) A (Vtr h (p4Q2PZ37BCX_finite b S h A) x) := by
  let J := Vtr h (p4Q2PZ37BCX_finite b S h A)
  have hd : DenseRange (I2[Single b (Region h S) (Tr h A)] : Obs →L[ℝ] Hil[Single b (Region h S) (Tr h A)]) :=
    ContinuousMap.toLp_denseRange ℝ _ ℝ (by norm_num)
  have hc : IsClosed {u | J (RefL b {(Idx h S e).val} (Region h S) (Finset.singleton_subset_iff.mpr (Idx h S e).property) (Tr h A) u) = RefL b {e.val} S (Finset.singleton_subset_iff.mpr e.property) A (J u)} :=
    isClosed_eq (J.continuous.comp (RefL b {(Idx h S e).val} (Region h S) (Finset.singleton_subset_iff.mpr (Idx h S e).property) (Tr h A)).continuous)
      ((RefL b {e.val} S (Finset.singleton_subset_iff.mpr e.property) A).continuous.comp J.continuous)
  refine closure_minimal ?_ hc (hd x)
  rintro _ ⟨f,rfl⟩
  change J (RefL b {(Idx h S e).val} (Region h S) (Finset.singleton_subset_iff.mpr (Idx h S e).property) (Tr h A) (I2[Single b (Region h S) (Tr h A)] f)) =
    RefL b {e.val} S (Finset.singleton_subset_iff.mpr e.property) A (J (I2[Single b (Region h S) (Tr h A)] f))
  have jp (g : Obs) : J (I2[Single b (Region h S) (Tr h A)] g) = I2[Single b S A] (Tpb h g) := p4Q2PZ37BCY_pull h (p4Q2PZ37BCX_finite b S h A) g
  rw [p4Q2PZ37AZS_refresh_toLp, jp, jp, p4Q2PZ37AZS_refresh_toLp]
  apply congrArg (I2[Single b S A])
  ext U
  have mp := p4Q2PZ37BCX_finite b {e.val} h U
  have reg : Region h {e.val} = {(Idx h S e).val} := by simp only [Finset.image_singleton]
  rw [reg] at mp
  change (∫ V, f V ∂Single b {(Idx h S e).val} (Tr h U)) = ∫ V, f (Tr h V) ∂Single b {e.val} U
  rw [← mp.map_eq, integral_map_of_stronglyMeasurable mp.measurable f.continuous.stronglyMeasurable]

theorem p4Q2PZ37BCY_finite (b : ℝ) (S : Finset IE) (h : Site)
    (A : Cfg) (t : ℝ) (x : Hil[Single b (Region h S) (Tr h A)]) :
    Vtr h (p4Q2PZ37BCX_finite b S h A) (T2 b (Region h S) (Tr h A) t x) =
    T2 b S A t (Vtr h (p4Q2PZ37BCX_finite b S h A) x) := by
  let J := (Vtr h (p4Q2PZ37BCX_finite b S h A)).toContinuousLinearMap
  refine p4Q2PZ37BAA_exp_intertwine (t • Gen b (Region h S) (Tr h A)) (t • Gen b S A) J ?_ x
  intro u
  simp only [ContinuousLinearMap.smul_apply, map_smul, p4Q2PZ37BAA_generator_split,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, map_sub,
    p4Q2PZ37BAA_refreshSum, ContinuousLinearMap.sum_apply, map_sum]
  have inj : Function.Injective (Idx h S) := by
    intro e f he
    have hv := congrArg Subtype.val he
    exact Subtype.ext ((p4Q2PZ37BCX_shift h).2.1 hv)
  have sur : Function.Surjective (Idx h S) := by
    intro z
    obtain ⟨e,he,eq⟩ := Finset.mem_image.mp z.property
    exact ⟨⟨e,he⟩,Subtype.ext eq⟩
  let E := Equiv.ofBijective (Idx h S) ⟨inj,sur⟩
  have card : Finset.card (Region h S) = Finset.card S :=
    Finset.card_image_of_injective _ (p4Q2PZ37BCX_shift h).2.1
  rw [card]
  congr 2
  symm
  exact Fintype.sum_equiv E _ _ (fun e => (p4Q2PZ37BCY_refresh b S e h A u).symm)

theorem p4Q2PZ37BCY_commute (beta : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (D : Subalgebra ℝ Obs) (T : NNReal → Hil[μ] →L[ℝ] Hil[μ])
    (hg : ∀ h : Site, MeasurePreserving (Tr h) μ μ)
    (hd : ∀ f : Obs, f ∈ D ↔ ∃ F : Finset IE, Local F f)
    (de : DenseRange (fun f : D => I2[μ] f.val))
    (ht : ∀ (t : NNReal) (f g : D) (S : ℕ → Finset IE) (A : ℕ → Cfg),
      (∀ U : Finset IE, ∀ᶠ n in atTop, U ⊆ S n) →
      Tendsto (fun n => Pair beta t (S n) (A n) f.val g.val) atTop
        (𝓝 ⟪I2[μ] g.val,T t (I2[μ] f.val)⟫_ℝ))
    (h : Site) (t : NNReal) (x : Hil[μ]) :
    T t (Vtr h (hg h) x) = Vtr h (hg h) (T t x) := by
  let J := Vtr h (hg h)
  have mem (f : D) : Tpb h f.val ∈ D := by
    obtain ⟨F,hf⟩ := (hd f.val).mp f.property
    refine (hd _).mpr ⟨Region (-h) F,?_⟩
    intro A B hab
    apply hf (Tr h A) (Tr h B)
    intro e he
    exact hab _ (Finset.mem_image_of_mem (ShiftE (-h)) he)
  let P : D → D := fun f => ⟨Tpb h f.val,mem f⟩
  have jp (f : D) : J (I2[μ] f.val) = I2[μ] (P f).val := p4Q2PZ37BCY_pull h (hg h) f.val
  obtain ⟨S,_,hs⟩ := p4Q2PZ37BBV_exhaust
  let A : ℕ → Cfg := fun _ => 1
  have hs' (F : Finset IE) : ∀ᶠ n in atTop, F ⊆ Region h (S n) := by
    filter_upwards [hs (Region (-h) F)] with n hn
    intro e he
    exact Finset.mem_image.mpr ⟨_,hn (Finset.mem_image_of_mem (ShiftE (-h)) he),
      (p4Q2PZ37BCX_shift h).2.2.1 e⟩
  have pair (f g : D) :
      ⟪J (I2[μ] g.val),T t (J (I2[μ] f.val))⟫_ℝ =
      ⟪J (I2[μ] g.val),J (T t (I2[μ] f.val))⟫_ℝ := by
    rw [J.inner_map_map, jp, jp]
    refine tendsto_nhds_unique (ht t (P f) (P g) S A hs)
      ((ht t f g (fun n => Region h (S n)) (fun n => Tr h (A n)) hs').congr ?_)
    intro n
    let K := Vtr h (p4Q2PZ37BCX_finite beta (S n) h (A n))
    have kp (u : D) : K (I2[Single beta (Region h (S n)) (Tr h (A n))] u.val) =
        I2[Single beta (S n) (A n)] (P u).val :=
      p4Q2PZ37BCY_pull h (p4Q2PZ37BCX_finite beta (S n) h (A n)) u.val
    have kt (u : Hil[Single beta (Region h (S n)) (Tr h (A n))]) :
        K (T2 beta (Region h (S n)) (Tr h (A n)) t u) = T2 beta (S n) (A n) t (K u) :=
      p4Q2PZ37BCY_finite beta (S n) h (A n) t u
    change ⟪I2[Single beta (Region h (S n)) (Tr h (A n))] g.val,
      T2 beta (Region h (S n)) (Tr h (A n)) t (I2[Single beta (Region h (S n)) (Tr h (A n))] f.val)⟫_ℝ =
      ⟪I2[Single beta (S n) (A n)] (P g).val,
      T2 beta (S n) (A n) t (I2[Single beta (S n) (A n)] (P f).val)⟫_ℝ
    rw [← K.inner_map_map, kt, kp, kp]
  have hc : IsClosed {u | T t (J u) = J (T t u)} :=
    isClosed_eq ((T t).continuous.comp J.continuous) (J.continuous.comp (T t).continuous)
  refine closure_minimal ?_ hc (de x)
  rintro _ ⟨f,rfl⟩
  change T t (J (I2[μ] f.val)) = J (T t (I2[μ] f.val))
  apply ext_inner_left ℝ
  intro y
  let v := T t (J (I2[μ] f.val))
  let w := J (T t (I2[μ] f.val))
  have cl : IsClosed {u | ⟪J u,v⟫_ℝ = ⟪J u,w⟫_ℝ} :=
    isClosed_eq (J.continuous.inner continuous_const) (J.continuous.inner continuous_const)
  have allY (u : Hil[μ]) : ⟪J u,v⟫_ℝ = ⟪J u,w⟫_ℝ := by
    refine closure_minimal ?_ cl (de u)
    rintro _ ⟨g,rfl⟩
    exact pair f g
  have hy := allY (Vtr (-h) (hg (-h)) y)
  have inv : J (Vtr (-h) (hg (-h)) y) = y := p4Q2PZ37BCY_inverse μ hg h y
  rw [inv] at hy
  exact hy

theorem p4Q2PZ37BCY_centered (μ : Measure Cfg)
    (ht : ∀ a : Site, MeasurePreserving (Tr a) μ μ)
    (hg : ∀ h : Site → G, MeasurePreserving (Gauge h) μ μ)
    (C : Submodule ℝ Hil[μ])
    (hm : ∀ x : Hil[μ], x ∈ C ↔ (∀ h : Site → G, Pull h (hg h) x = x) ∧ (∫ X, x X ∂μ) = 0)
    (a : Site) (x : Hil[μ]) :
    Vtr a (ht a) x ∈ C ↔ x ∈ C := by
  have stable (b : Site) (y : Hil[μ]) (hy : y ∈ C) : Vtr b (ht b) y ∈ C := by
    obtain ⟨fix,mean⟩ := (hm y).mp hy
    apply (hm _).mpr
    constructor
    · intro h
      let k : Site → G := fun z => h (z + -b)
      have eq (U : Cfg) : Tr b (Gauge h U) = Gauge k (Tr b U) := by
        funext e
        simp [k,integerHypercubicShift,add_right_comm]
      have hk := Lp.coeFn_compMeasurePreserving y (hg k)
      change (⇑(Pull k (hg k) y)) =ᵐ[μ] (fun U => y (Gauge k U)) at hk
      rw [fix k] at hk
      have hb := Lp.coeFn_compMeasurePreserving y (ht b)
      apply Lp.ext
      filter_upwards [Lp.coeFn_compMeasurePreserving (Vtr b (ht b) y) (hg h),
        (hg h).quasiMeasurePreserving.ae_eq hb, (ht b).quasiMeasurePreserving.ae_eq hk,
        hb] with U hu hv hw hz
      exact hu.trans (hv.trans ((congrArg (fun Z => y Z) (eq U)).trans (hw.symm.trans hz.symm)))
    · calc
        _ = ∫ U, y (Tr b U) ∂μ := integral_congr_ae (Lp.coeFn_compMeasurePreserving y (ht b))
        _ = ∫ U, y U ∂μ := by
          have hs : AEStronglyMeasurable (fun U => y U) (Measure.map (Tr b) μ) := by
            rw [(ht b).map_eq]
            exact (Lp.memLp y).aestronglyMeasurable
          rw [← integral_map (ht b).measurable.aemeasurable hs, (ht b).map_eq]
        _ = 0 := mean
  refine ⟨fun hx => ?_,stable a x⟩
  have hi := (Vtr a (ht a)).injective (p4Q2PZ37BCY_inverse μ ht a (Vtr a (ht a) x))
  have hy := stable (-a) _ hx
  rw [hi] at hy
  exact hy

theorem p4Q2PZ37BCY_joint (beta : ℝ) (hb : |beta| ≤ 1/6912) :
      ∃ (μ : Measure Cfg) (_hp : IsProbabilityMeasure μ) (D : Subalgebra ℝ Obs) (T : NNReal → Hil[μ] →L[ℝ] Hil[μ]), (∀ S : Finset IE, p4Q2PZ37AYY_singleKernel beta S ∘ₘ μ = μ) ∧ ∃ ht : ∀ a : Site, MeasurePreserving (Tr a) μ μ, (∀ a t x, T t (Vtr a (ht a) x) = Vtr a (ht a) (T t x)) ∧ ∃ hg : ∀ h : Site → G, MeasurePreserving (Gauge h) μ μ, (∃ C : Submodule ℝ Hil[μ], (Nontrivial C ∧ 0 < (∫ X, (Cent(μ) X)^2 ∂μ) ∧ ∃ x : Hil[μ], x ∈ C ∧ x ≠ 0 ∧ ∀ᵐ X ∂μ, x X = Cent(μ) X) ∧ IsClosed (C : Set Hil[μ]) ∧ (∀ x : Hil[μ], x ∈ C ↔ (∀ h : Site → G, Pull h (hg h) x = x) ∧ (∫ X, x X ∂μ) = 0) ∧ (∀ a x, Vtr a (ht a) x ∈ C ↔ x ∈ C) ∧ (∀ t x, x ∈ C → T t x ∈ C) ∧ ∃ B : NNReal → C →L[ℝ] C, (∀ t (x : C), (B t x).val = T t x.val) ∧ B 0 = 1 ∧ (∀ s t, B (s+t) = B s * B t) ∧
      (∀ t, ‖B t‖ ≤ 1) ∧ (∀ x : C, Continuous (fun t => B t x)) ∧ (∀ t (x y : C), ⟪B t x,y⟫_ℝ = ⟪x,B t y⟫_ℝ) ∧ (∀ t (x : C), ‖B t x‖ ≤ Real.exp (-(1-72*|beta|)*(t : ℝ)) * ‖x‖ ∧ ‖B t x‖ ≤ Real.exp (-95*(t : ℝ)/96) * ‖x‖) ∧ ∃ A : Submodule ℝ (C × C), IsClosed (A : Set (C × C)) ∧ (∀ x y : C, (x,y) ∈ A ↔ RG(B,x,y)) ∧
      (∀ x y : C, (x,y) ∈ A → RG(T,x.val,y.val)) ∧ (∀ x y z : C, (x,y) ∈ A → (x,z) ∈ A → y = z) ∧ Dense {x : C | ∃ y : C, (x,y) ∈ A} ∧ (∀ x y : C, (x,y) ∈ A ↔ ∀ u v : C, (u,v) ∈ A → ⟪v,x⟫_ℝ = ⟪u,y⟫_ℝ) ∧ (∀ x y : C, (x,y) ∈ A → (1-72*|beta|)*‖x‖^2 ≤ ⟪x,-y⟫_ℝ ∧ (95/96)*‖x‖^2 ≤ ⟪x,-y⟫_ℝ) ∧ (∀ a : ℝ, a < 1-72*|beta| → ∃ Rv : C →L[ℝ] C, ‖Rv‖ ≤ (1-72*|beta|-a)⁻¹ ∧
      ∀ f x : C, Rv f = x ↔ (x,-f - a • x) ∈ A) ∧ {a : ℝ | ¬ ∃ Rv : C →L[ℝ] C, ∀ f x : C, Rv f = x ↔ (x,-f - a • x) ∈ A} ⊆ Set.Ici (1-72*|beta|)) ∧ (∃ K : Submodule ℝ Hil[μ], Result(μ,K) ∧ closure (I2[μ] '' (WA : Set Obs)) = (K : Set Hil[μ]) ∧ IsClosed (K : Set Hil[μ]) ∧ (∀ x : Hil[μ], x ∈ K ↔ ∀ h : Site → G, Pull h (hg h) x = x) ∧ (∀ t x, x ∈ K → T t x ∈ K) ∧ (∀ (p : Walk) (a : Site), Joins p a a → ∀ t : NNReal, T t (I2[μ] (⟨W p,(p4Q2PZ37BCO_observable p).1⟩ : Obs)) ∈ K) ∧ ∃ B : NNReal → K →L[ℝ] K, (∀ t (x : K), (B t x).val = T t x.val) ∧ B 0 = 1 ∧ (∀ s t, B (s+t) = B s * B t) ∧ (∀ t, ‖B t‖ ≤ 1) ∧ (∀ x : K, Continuous (fun t => B t x)) ∧ (∀ t (x y : K), ⟪B t x,y⟫_ℝ = ⟪x,B t y⟫_ℝ) ∧ (∀ t (x : K), (∫ X, (B t x).val X ∂μ) = ∫ X, x.val X ∂μ) ∧ (∀ t (x : K), NN μ x.val → NN μ (B t x).val) ∧
      (∀ t (x : K), (∫ X, x.val X ∂μ) = 0 → ‖B t x‖ ≤ Real.exp (-(1-72*|beta|)*(t : ℝ)) * ‖x‖ ∧ ‖B t x‖ ≤ Real.exp (-95*(t : ℝ)/96) * ‖x‖)) ∧ (∀ (h : Site → G) (t : NNReal) (x : Hil[μ]), T t (Pull h (hg h) x) = Pull h (hg h) (T t x)) ∧ (∀ (p : Walk) (a : Site), Joins p a a → ∀ (h : Site → G) (t : NNReal), Pull h (hg h) (T t (I2[μ] (⟨W p,(p4Q2PZ37BCO_observable p).1⟩ : Obs))) = T t (I2[μ] (⟨W p,(p4Q2PZ37BCO_observable p).1⟩ : Obs))) ∧ (∀ f : Obs, f ∈ D ↔ ∃ F : Finset IE, Local F f) ∧ DenseRange (fun f : D => I2[μ] f.val) ∧ (∀ t, ‖T t‖ ≤ 1) ∧ T 0 = 1 ∧ (∀ s t, T (s+t) = T s * T t) ∧ (∀ (J : Finset IE) (f : D), Local J f.val → ∀ s t : NNReal, ‖T s (I2[μ] f.val) - T t (I2[μ] f.val)‖ ≤ (J.card : ℝ) * (2 * ‖I2[μ] f.val‖) * ‖(s : ℝ) - (t : ℝ)‖) ∧ (∀ x : Hil[μ], Continuous (fun t => T t x)) ∧ (∀ (t : NNReal) (f g : D) (S : ℕ → Finset IE) (A : ℕ → Cfg), (∀ U : Finset IE, ∀ᶠ n in atTop, U ⊆ S n) → Tendsto (fun n => Pair beta t (S n) (A n) f.val g.val) atTop (𝓝 ⟪I2[μ] g.val,T t (I2[μ] f.val)⟫_ℝ)) ∧ (∀ t, T t (I2[μ] 1) = I2[μ] 1) ∧ (∀ t, (T t).adjoint = T t) ∧ (∀ (t : NNReal) (x : Hil[μ]), NN μ x → NN μ (T t x)) ∧ (∀ (t : NNReal) (x : Hil[μ]), (∫ X, T t x X ∂μ) = ∫ X, x X ∂μ) ∧
      (∀ (t : NNReal) (x : Hil[μ]), (∫ X, x X ∂μ) = 0 → (∫ X, T t x X ∂μ) = 0) ∧ (∀ f g : Obs, Continuous (fun t => ⟪I2[μ] g,T t (I2[μ] f)⟫_ℝ - (∫ X, f X ∂μ) * (∫ X, g X ∂μ))) ∧ (∀ (t : NNReal) (x : Hil[μ]), (∫ X, x X ∂μ) = 0 → ‖T t x‖ ≤ Real.exp (-(1-72*|beta|)*(t : ℝ)) * ‖x‖ ∧ ‖T t x‖ ≤ Real.exp (-95*(t : ℝ)/96) * ‖x‖ ∧ (1-Real.exp (-(1-72*|beta|)*(t : ℝ)))*‖x‖^2 ≤ ⟪x,x-T t x⟫_ℝ) ∧ (∀ (J F : Finset IE) (f g : D), Local J f.val → Local F g.val → ∀ a b : ℝ, 0 < a → 0 ≤ b → (∀ U, |f.val U| ≤ a) → (∀ U, |g.val U| ≤ b) → ∀ (t : NNReal) (k : ℕ), 0 < k → Disjoint (Ball F (k-1)) J → Cost μ f.val a ≤ Real.log 2 ∧ |⟪I2[μ] g.val,T t (I2[μ] f.val)⟫_ℝ - (∫ X, f.val X ∂μ) * (∫ X, g.val X ∂μ)| ≤ min (‖I2[μ] g.val‖ * (Real.exp (-(1-72*|beta|)*(t : ℝ)) * ‖I2[μ] f.val‖)) (Amp J F a b (Cost μ f.val a) * Real.exp (-(7/80 : ℝ)*(t : ℝ) - (7/23040 : ℝ)*(k : ℝ)))) ∧ ∃ V : Submodule ℝ Hil[μ], Dense (V : Set Hil[μ]) ∧ (∀ x, x ∈ V ↔ BddAbove (Set.range fun n : ℕ => Q(T,x,n))) ∧ (∀ x ∈ V, 0 ≤ En(T,x) ∧ Tendsto (fun n : ℕ => Q(T,x,n)) atTop (𝓝 En(T,x))) ∧ (∀ x ∈ V, ∀ a : ℝ, En(T,a • x) = a^2 * En(T,x)) ∧ (∀ x ∈ V, ∀ y ∈ V, En(T,x+y) + En(T,x-y) = 2*En(T,x) + 2*En(T,y)) ∧ (∀ b : ℝ, IsClosed {x : Hil[μ] | x ∈ V ∧ En(T,x) ≤ b}) ∧ (∀ x y : Hil[μ], RG(T,x,y) → x ∈ V ∧ En(T,x) = ⟪x,-y⟫_ℝ) ∧ (∀ x ∈ V, I2[μ] 1 - Lp.posPart (I2[μ] 1 - Lp.posPart x) ∈ V ∧ En(T,I2[μ] 1 - Lp.posPart (I2[μ] 1 - Lp.posPart x)) ≤ En(T,x)) ∧ (∀ x ∈ V, (1-72*|beta|)*‖x - (∫ X, x X ∂μ) • I2[μ] 1‖^2 ≤ En(T,x) ∧ ‖x - (∫ X, x X ∂μ) • I2[μ] 1‖^2 ≤ (96/95)*En(T,x)) ∧ (∀ x y : Hil[μ], (∀ᵐ X ∂μ, x X = Real.exp (y X)) → (∀ t : NNReal, (1-Rate(t))*Ent μ (fun X => x X) ≤ ⟪y,x - T t x⟫_ℝ) ∧ (x ∈ V → y ∈ V → (7/20)*Ent μ (fun X => x X) ≤ (En(T,x+y) - En(T,x-y))/4)) ∧ (∀ (x : Hil[μ]), NN μ x → ∀ t : NNReal, Ent μ (fun X => T t x X) ≤ Rate(t)*Ent μ (fun X => x X)) ∧ ∃ S : NNReal → L μ →L[ℝ] L μ,
      (∀ h t u, S t (Pone h (hg h) u) = Pone h (hg h) (S t u)) ∧ (∃ K : Submodule ℝ Hil[μ], IsClosed (K : Set Hil[μ]) ∧ (∀ x : Hil[μ], x ∈ K ↔ ∀ h : Site → G, Pull h (hg h) x = x) ∧
      ∃ B : NNReal → K →L[ℝ] K, (∀ t (x : K), (B t x).val = T t x.val) ∧ B 0 = 1 ∧ (∀ s t, B (s+t) = B s * B t) ∧ (∀ t, ‖B t‖ ≤ 1) ∧ (∀ x : K, Continuous (fun t => B t x)) ∧ Dense {x : K | x.val ∈ V} ∧
      (∀ x : K, (x.val ∈ V ↔ BddAbove (Set.range fun n : ℕ => Q(B,x,n))) ∧ En(B,x) = En(T,x.val)) ∧ (∀ x : K, x.val ∈ V → (1-72*|beta|)*‖x.val - (∫ X, x.val X ∂μ) • I2[μ] 1‖^2 ≤ En(B,x) ∧ ‖x.val - (∫ X, x.val X ∂μ) • I2[μ] 1‖^2 ≤ (96/95)*En(B,x)) ∧
      (∀ x y : K, (∀ᵐ X ∂μ, x.val X = Real.exp (y.val X)) → x.val ∈ V → y.val ∈ V → (7/20)*Ent μ (fun X => x.val X) ≤ (En(B,x+y) - En(B,x-y))/4) ∧ (∀ x : K, NN μ x.val → ∀ t : NNReal, Ent μ (fun X => (B t x).val X) ≤ Rate(t)*Ent μ (fun X => x.val X)) ∧
      ∃ F : Submodule ℝ (L μ), IsClosed (F : Set (L μ)) ∧ (∀ u : L μ, u ∈ F ↔ ∀ h : Site → G, Pone h (hg h) u = u) ∧ (∀ x : K, Embed μ x.val ∈ F) ∧
      ∃ U : NNReal → F →L[ℝ] F, (∀ t (u : F), (U t u).val = S t u.val) ∧ U 0 = 1 ∧ (∀ s t, U (s+t) = U s * U t) ∧ (∀ t u, ‖U t u‖ ≤ ‖u‖) ∧ (∀ t (u : F), 0 ≤ u.val → 0 ≤ (U t u).val) ∧
      (∀ t (u : F), (∫ X, (U t u).val X ∂μ) = ∫ X, u.val X ∂μ) ∧ (∀ u : F, 0 ≤ u.val → Integrable (fun X => Psi (u.val X)) μ → ∀ t : NNReal, Integrable (fun X => Psi ((U t u).val X)) μ ∧ Ent μ (fun X => (U t u).val X) ≤ Rate(t)*Ent μ (fun X => u.val X) ∧
      ((∫ X, u.val X ∂μ) = 1 → (∫ X, |(U t u).val X - 1| ∂μ) ≤ Real.sqrt (2*Ent μ (fun X => u.val X))*Real.exp (-(7/40 : ℝ)*(t : ℝ)) ∧ ∀ (p : Walk) (a : Site), Joins p a a → ∀ d : ℕ,
      (∀ h : Site → G, ∀ X, R beta (Ball (Supp p) d) (W p) (Gauge h X) = R beta (Ball (Supp p) d) (W p) X) ∧ |(∫ X, (U t u).val X * R beta (Ball (Supp p) d) (W p) X ∂μ) - (∫ X, W p X ∂μ)| ≤ ((2*1*((Supp p).card : ℝ)) * ((qβ beta)^d * qβ beta / (1-qβ beta))) *
      (Real.sqrt (2*Ent μ (fun X => u.val X))*Real.exp (-(7/40 : ℝ)*(t : ℝ)))))) ∧ (∀ t v, S t (Embed μ v) = Embed μ (T t v)) ∧ (∀ t (F : L μ →L[ℝ] L μ), (∀ v, F (Embed μ v) = Embed μ (T t v)) → S t = F) ∧ S 0 = 1 ∧ (∀ s t, S (s+t) = S s * S t) ∧ (∀ t u, ‖S t u‖ ≤ ‖u‖) ∧ (∀ t u, (∫ U, S t u U ∂μ) = ∫ U, u U ∂μ) ∧ (∀ t u, 0 ≤ u → 0 ≤ S t u) ∧ (∀ t, S t (Embed μ (I2[μ] 1)) = Embed μ (I2[μ] 1)) ∧ (∀ u : L μ, 0 ≤ u → Integrable (fun X => Psi (u X)) μ → ∀ t : NNReal, Integrable (fun X => Psi (S t u X)) μ ∧ Ent μ (fun X => S t u X) ≤ Rate(t)*Ent μ (fun X => u X) ∧ ((∫ U, u U ∂μ) = 1 → (∫ U, |S t u U - 1| ∂μ) ≤ Real.sqrt (2*Ent μ (fun U => u U))*Real.exp (-(7/40 : ℝ)*(t : ℝ)) ∧ ∀ (F : Finset IE) (d : ℕ) (O : Obs) (M : ℝ), 0 ≤ M → (∀ U, |O U| ≤ M) → Local F O →
      |(∫ U, S t u U * R beta (Ball F d) O U ∂μ) - (∫ U, O U ∂μ)| ≤ ((2*M*(F.card : ℝ)) * ((qβ beta)^d * qβ beta / (1-qβ beta))) * (Real.sqrt (2*Ent μ (fun U => u U))*Real.exp (-(7/40 : ℝ)*(t : ℝ))))) ∧ ∀ (p q : Walk) (a b : Site), Joins p a a → Joins q b b → ∃ f g : D, (∀ U, f.val U = W p U) ∧ (∀ U, g.val U = W q U) ∧ (∀ h : Site → G, ∀ U, f.val (Gauge h U) = f.val U ∧ g.val (Gauge h U) = g.val U) ∧ (∀ (t : NNReal) (k : ℕ), 0 < k → Disjoint (Ball (Supp q) (k-1)) (Supp p) → Cost μ f.val 1 ≤ Real.log 2 ∧ |⟪I2[μ] g.val,T t (I2[μ] f.val)⟫_ℝ - (∫ X, f.val X ∂μ) * (∫ X, g.val X ∂μ)| ≤ min (‖I2[μ] g.val‖ * (Real.exp (-(1-72*|beta|)*(t : ℝ)) * ‖I2[μ] f.val‖)) (Amp (Supp p) (Supp q) 1 1 (Cost μ f.val 1) * Real.exp (-(7/80 : ℝ)*(t : ℝ) - (7/23040 : ℝ)*(k : ℝ)))) ∧ ∀ (u : L μ), 0 ≤ u → Integrable (fun X => Psi (u X)) μ → (∫ U, u U ∂μ) = 1 → ∀ (t : NNReal) (d : ℕ), |(∫ U, S t u U * R beta (Ball (Supp q) d) g.val U ∂μ) - (∫ U, g.val U ∂μ)| ≤
      ((2*1*((Supp q).card : ℝ)) * ((qβ beta)^d * qβ beta / (1-qβ beta))) * (Real.sqrt (2*Ent μ (fun U => u U))*Real.exp (-(7/40 : ℝ)*(t : ℝ))) := by

  obtain ⟨μ,hp,D,T,hi,ht,hg,center,rest⟩ := p4Q2PZ37BCX_joint beta hb
  letI : IsProbabilityMeasure μ := hp
  obtain ⟨C,hn,hc,hm,tail⟩ := center
  refine ⟨μ,hp,D,T,hi,ht,?_,hg,⟨C,hn,hc,hm,p4Q2PZ37BCY_centered μ ht hg C hm,tail⟩,rest⟩
  obtain ⟨_,_,_,hd,de,_,_,_,_,_,lim,_⟩ := rest
  exact p4Q2PZ37BCY_commute beta μ D T ht hd de lim

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCY_pull
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCY_inverse
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCY_refresh
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCY_finite
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCY_commute
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCY_centered
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCY_joint
