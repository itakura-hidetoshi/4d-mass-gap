import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeTranslationClusteringV5_PZ37BCZ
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
local instance bdaProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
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

set_option quotPrecheck false
local notation "Axis" => (fun (i : Fin 4) (n : ℕ) =>
  (fun j : Fin 4 => if j = i then (n : ℤ) else 0 : Site))
local notation "Width" => (fun (J F : Finset IE) (i : Fin 4) =>
  Finset.sup (F ×ˢ J) (fun z : IE × IE =>
    Int.natAbs (Prod.fst (Prod.snd z) i - Prod.fst (Prod.fst z) i)))
set_option quotPrecheck true
local notation "Factor" => (fun (r : ℕ) (m c : ℝ) =>
  max m c * Real.exp ((7/23040 : ℝ)*(r : ℝ)))
local notation "Pref(" μ "," J "," F "," f "," g "," a "," b "," i ")" =>
  (Factor (Width J F i) (‖I2[μ] g‖ * ‖I2[μ] f‖) (Amp J F a b (Cost μ f a)))
set_option quotPrecheck false
local notation "Est(" μ "," T "," ht "," J "," F "," f "," g "," a "," b "," i ")" =>
  (Cost μ f a ≤ Real.log 2 ∧
    (∀ (n : ℕ) (t : NNReal),
      |⟪Vtr (-Axis i n) (ht (-Axis i n)) (I2[μ] g),T t (I2[μ] f)⟫_ℝ -
        (∫ X, f X ∂μ) * (∫ X, g X ∂μ)| ≤
        Pref(μ,J,F,f,g,a,b,i) * Real.exp (-(7/80 : ℝ)*(t : ℝ) - (7/23040 : ℝ)*(n : ℝ))) ∧
    ∀ n : ℕ, |⟪Vtr (-Axis i n) (ht (-Axis i n)) (I2[μ] g),I2[μ] f⟫_ℝ -
        (∫ X, f X ∂μ) * (∫ X, g X ∂μ)| ≤
        Pref(μ,J,F,f,g,a,b,i) * Real.exp (-(7/23040 : ℝ)*(n : ℝ)))
set_option quotPrecheck true

theorem p4Q2PZ37BDA_local (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (D : Subalgebra ℝ Obs) (T : NNReal → Hil[μ] →L[ℝ] Hil[μ])
    (ht : ∀ a : Site, MeasurePreserving (Tr a) μ μ)
    (hd : ∀ f : Obs, f ∈ D ↔ ∃ F : Finset IE, Local F f)
    (h : ∀ (J F : Finset IE) (f g : Obs), Local J f → Local F g → ∀ a b : ℝ,
      0 < a → 0 ≤ b → (∀ U, |f U| ≤ a) → (∀ U, |g U| ≤ b) → ∀ i : Fin 4, Est(μ,T,ht,J,F,f,g,a,b,i))
    (i : Fin 4) (f g : D) :
    Tendsto (fun n : ℕ => ⟪Vtr (-Axis i n) (ht (-Axis i n)) (I2[μ] g.val),I2[μ] f.val⟫_ℝ)
      atTop (𝓝 (⟪I2[μ] 1,I2[μ] f.val⟫_ℝ * ⟪I2[μ] 1,I2[μ] g.val⟫_ℝ)) := by
  obtain ⟨J,hf⟩ := (hd f.val).mp f.property
  obtain ⟨F,hg⟩ := (hd g.val).mp g.property
  have avg (w : Obs) : ⟪I2[μ] 1,I2[μ] w⟫_ℝ = ∫ X, w X ∂μ := by
    rw [p4Q2PZ37BCF_mean]
    exact integral_congr_ae (ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) (μ := μ) (𝕜 := ℝ) w)
  rw [avg,avg]
  have bound (w : Obs) (U : Cfg) : |w U| ≤ ‖w‖ := by
    rw [← Real.norm_eq_abs]
    exact w.norm_coe_le_norm U
  have he := (h J F f.val g.val hf hg (‖f.val‖+1) ‖g.val‖ (by positivity)
    (norm_nonneg _) (fun U => (bound f.val U).trans (le_add_of_nonneg_right zero_le_one))
    (bound g.val) i).2.2
  let c := Pref(μ,J,F,f.val,g.val,‖f.val‖+1,‖g.val‖,i)
  have hb : Real.exp (-(7/23040 : ℝ)) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by norm_num)
  have hs : Tendsto (fun n : ℕ => Real.exp (-(7/23040 : ℝ)) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le hb
  have hc := hs.const_mul c
  rw [mul_zero] at hc
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hc.eventually (gt_mem_nhds hε)] with n hn
  rw [Real.dist_eq]
  refine lt_of_le_of_lt (he n) ?_
  rw [mul_comm (-(7/23040 : ℝ)) (n : ℝ),Real.exp_nat_mul]
  exact hn

theorem p4Q2PZ37BDA_extend {H A : Type} [NormedAddCommGroup H]
    (q : A → H) (de : DenseRange q) (u : ℕ → H → ℝ) (v : H → ℝ) (M : ℝ)
    (hu : ∀ (n : ℕ) (x y : H), |u n x - u n y| ≤ M * ‖x - y‖)
    (hv : Continuous v)
    (hd : ∀ d : A, Tendsto (fun n => u n (q d)) atTop (𝓝 (v (q d))))
    (x : H) : Tendsto (fun n => u n x) atTop (𝓝 (v x)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hc : Continuous (fun y => M * ‖x - y‖ + dist (v y) (v x)) := by fun_prop
  have hx : M * ‖x - x‖ + dist (v x) (v x) < ε/2 := by simpa only [sub_self,norm_zero,mul_zero,dist_self,add_zero] using half_pos he
  have hs : {y : H | M * ‖x - y‖ + dist (v y) (v x) < ε/2} ∈ 𝓝 x :=
    (hc.continuousAt (x := x)).eventually (gt_mem_nhds hx)
  obtain ⟨δ,hδ,hs'⟩ := Metric.mem_nhds_iff.mp hs
  obtain ⟨d,hz⟩ := Metric.denseRange_iff.mp de x δ hδ
  have hm : M * ‖x - q d‖ + dist (v (q d)) (v x) < ε/2 :=
    hs' (Metric.mem_ball'.mpr hz)
  filter_upwards [Metric.tendsto_nhds.mp (hd d) (ε/2) (half_pos he)] with n hn
  have ha : dist (u n x) (u n (q d)) ≤ M * ‖x - q d‖ := by
    rw [Real.dist_eq]
    exact hu n x (q d)
  calc
    dist (u n x) (v x) ≤ dist (u n x) (u n (q d)) + dist (u n (q d)) (v x) :=
      dist_triangle _ _ _
    _ ≤ M * ‖x - q d‖ + (dist (u n (q d)) (v (q d)) + dist (v (q d)) (v x)) :=
      add_le_add ha (dist_triangle _ _ _)
    _ < ε := by linarith only [hm,hn]

theorem p4Q2PZ37BDA_dense {H A : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (e : H) (q : A → H) (de : DenseRange q) (U : ℕ → H →ₗᵢ[ℝ] H)
    (hd : ∀ f g : A, Tendsto (fun n => ⟪U n (q g),q f⟫_ℝ) atTop
      (𝓝 (⟪e,q f⟫_ℝ * ⟪e,q g⟫_ℝ)))
    (x y : H) : Tendsto (fun n => ⟪U n y,x⟫_ℝ) atTop (𝓝 (⟪e,x⟫_ℝ * ⟪e,y⟫_ℝ)) := by
  have hfirst (f : A) : Tendsto (fun n => ⟪U n y,q f⟫_ℝ) atTop
      (𝓝 (⟪e,q f⟫_ℝ * ⟪e,y⟫_ℝ)) := by
    refine p4Q2PZ37BDA_extend q de (fun n z => ⟪U n z,q f⟫_ℝ)
      (fun z => ⟪e,q f⟫_ℝ * ⟪e,z⟫_ℝ) ‖q f‖ ?_ (by fun_prop) (hd f) y
    intro n v w
    rw [← inner_sub_left, ← map_sub]
    exact (abs_real_inner_le_norm (U n (v - w)) (q f)).trans_eq (by rw [(U n).norm_map,mul_comm])
  refine p4Q2PZ37BDA_extend q de (fun n z => ⟪U n y,z⟫_ℝ)
    (fun z => ⟪e,z⟫_ℝ * ⟪e,y⟫_ℝ) ‖y‖ ?_ (by fun_prop) hfirst x
  intro n v w
  rw [← inner_sub_right]
  exact (abs_real_inner_le_norm (U n y) (v - w)).trans_eq (by rw [(U n).norm_map])

theorem p4Q2PZ37BDA_mixing (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (D : Subalgebra ℝ Obs) (ht : ∀ a : Site, MeasurePreserving (Tr a) μ μ)
    (de : DenseRange (fun f : D => I2[μ] f.val)) (i : Fin 4)
    (hd : ∀ f g : D, Tendsto
      (fun n : ℕ => ⟪Vtr (-Axis i n) (ht (-Axis i n)) (I2[μ] g.val),I2[μ] f.val⟫_ℝ)
      atTop (𝓝 (⟪I2[μ] 1,I2[μ] f.val⟫_ℝ * ⟪I2[μ] 1,I2[μ] g.val⟫_ℝ)))
    (x y : Hil[μ]) :
    Tendsto (fun n : ℕ => ⟪Vtr (-Axis i n) (ht (-Axis i n)) y,x⟫_ℝ)
      atTop (𝓝 ((∫ X, x X ∂μ) * (∫ X, y X ∂μ))) ∧
    Tendsto (fun n : ℕ => ⟪x,Vtr (Axis i n) (ht (Axis i n)) y⟫_ℝ)
      atTop (𝓝 ((∫ X, x X ∂μ) * (∫ X, y X ∂μ))) := by
  have h := p4Q2PZ37BDA_dense (I2[μ] 1) (fun f : D => I2[μ] f.val) de
    (fun n : ℕ => Vtr (-Axis i n) (ht (-Axis i n))) hd
  rw [← p4Q2PZ37BCF_mean μ x, ← p4Q2PZ37BCF_mean μ y]
  refine ⟨h x y,?_⟩
  have k := h y x
  rw [mul_comm] at k
  refine k.congr ?_
  intro n
  have j := (Vtr (Axis i n) (ht (Axis i n))).inner_map_map
    (Vtr (-Axis i n) (ht (-Axis i n)) x) y
  rw [p4Q2PZ37BCY_inverse μ ht (Axis i n) x] at j
  exact j.symm

theorem p4Q2PZ37BDA_action (μ : Measure Cfg)
    (ht : ∀ a : Site, MeasurePreserving (Tr a) μ μ) :
    (∀ x : Hil[μ], Vtr 0 (ht 0) x = x) ∧
    ∀ (a b : Site) (x : Hil[μ]),
      Vtr a (ht a) (Vtr b (ht b) x) = Vtr (b+a) (ht (b+a)) x := by
  constructor
  · intro x
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving x (ht 0)] with U hu
    exact hu.trans (congrArg (fun Y => x Y) ((p4Q2PZ37BCX_shift 0).2.2.2.2.1 U))
  intro a b x
  have h := Lp.coeFn_compMeasurePreserving x (ht b)
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving (Vtr b (ht b) x) (ht a),
    (ht a).quasiMeasurePreserving.ae_eq h,Lp.coeFn_compMeasurePreserving x (ht (b+a))]
    with U hu hv hw
  have he := (p4Q2PZ37BCX_shift b).2.2.2.2.2 a U
  exact hu.trans (hv.trans ((congrArg (fun Y => x Y) he).trans hw.symm))

theorem p4Q2PZ37BDA_fixed (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (ht : ∀ a : Site, MeasurePreserving (Tr a) μ μ) (i : Fin 4)
    (mix : ∀ x y : Hil[μ], Tendsto (fun n : ℕ => ⟪x,Vtr (Axis i n) (ht (Axis i n)) y⟫_ℝ)
      atTop (𝓝 ((∫ X, x X ∂μ) * (∫ X, y X ∂μ)))) :
    (∀ x : Hil[μ], Vtr (Axis i 1) (ht (Axis i 1)) x = x ↔ x = (∫ X, x X ∂μ) • I2[μ] 1) ∧
    (∀ s : Set Cfg, MeasurableSet s → (Tr (Axis i 1) ⁻¹' s) =ᵐ[μ] s → μ s = 0 ∨ μ s = 1) := by
  have fixed (x : Hil[μ]) : Vtr (Axis i 1) (ht (Axis i 1)) x = x ↔ x = (∫ X, x X ∂μ) • I2[μ] 1 := by
    constructor
    · intro hy
      obtain ⟨hz,ha⟩ := p4Q2PZ37BDA_action μ ht
      have hx (n : ℕ) : Vtr (Axis i n) (ht (Axis i n)) x = x := by
        induction n with
        | zero =>
          have h0 : Axis i 0 = 0 := by
            funext j
            simp
          rw [h0,hz]
        | succ n ih =>
          have hs : Axis i (n+1) = Axis i n + Axis i 1 := by
            funext j
            by_cases hj : j = i <;> simp [hj]
          rw [hs,← ha,ih,hy]
      apply ext_inner_left ℝ
      intro y
      have hk : Tendsto (fun _ : ℕ => ⟪y,x⟫_ℝ) atTop
          (𝓝 ((∫ X, y X ∂μ) * (∫ X, x X ∂μ))) := by
        refine (mix y x).congr ?_
        intro n
        rw [hx n]
      have he : ⟪y,I2[μ] 1⟫_ℝ = ∫ X, y X ∂μ := by
        rw [real_inner_comm,p4Q2PZ37BCF_mean]
      rw [real_inner_smul_right,he,mul_comm]
      exact tendsto_nhds_unique tendsto_const_nhds hk
    intro h
    have he : Vtr (Axis i 1) (ht (Axis i 1)) (I2[μ] 1) = I2[μ] 1 :=
      p4Q2PZ37BCY_pull (Axis i 1) (ht (Axis i 1)) 1
    rw [h,map_smul,he]
  refine ⟨fixed,?_⟩
  intro s hs hinv
  let a := Axis i 1
  let g : Cfg → ℝ := s.indicator (fun _ => (1 : ℝ))
  have hmem : MemLp g (2 : ℝ≥0∞) μ := MemLp.indicator hs (memLp_const (1 : ℝ))
  let x : Hil[μ] := hmem.toLp g
  have rep : (fun U => x U) =ᵐ[μ] g := hmem.coeFn_toLp
  have he : Vtr a (ht a) x = x := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving x (ht a),
      (ht a).quasiMeasurePreserving.ae_eq rep,rep,hinv] with U h1 h2 h3 h4
    have hiff : Tr a U ∈ s ↔ U ∈ s := Iff.of_eq h4
    have hg : g (Tr a U) = g U := by
      by_cases hu : U ∈ s
      · exact (Set.indicator_of_mem (hiff.mpr hu) (fun _ => (1 : ℝ))).trans (Set.indicator_of_mem hu (fun _ => (1 : ℝ))).symm
      · exact (Set.indicator_of_notMem (mt hiff.mp hu) (fun _ => (1 : ℝ))).trans (Set.indicator_of_notMem hu (fun _ => (1 : ℝ))).symm
    exact h1.trans (h2.trans (hg.trans h3.symm))
  let c := ∫ X, x X ∂μ
  have hc : x = c • I2[μ] 1 := (fixed x).mp he
  have hconst : ∀ᵐ U ∂μ, g U = c := by
    have sm := Lp.coeFn_smul c (I2[μ] (1 : Obs) : Hil[μ])
    rw [← hc] at sm
    filter_upwards [rep,sm,ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) (μ := μ) (𝕜 := ℝ) (1 : Obs)]
      with U h1 h2 h3
    change x U = c * (I2[μ] (1 : Obs)) U at h2
    change (I2[μ] (1 : Obs)) U = (1 : ℝ) at h3
    rw [h3,mul_one] at h2
    exact h1.symm.trans h2
  by_cases hc1 : c = 1
  · right
    refine (measure_congr ?_).trans (measure_univ (μ := μ))
    filter_upwards [hconst] with U hu
    apply propext
    refine ⟨fun _ => Set.mem_univ U,fun _ => ?_⟩
    by_contra hU
    have h0 : g U = 0 := Set.indicator_of_notMem hU (fun _ => (1 : ℝ))
    exact zero_ne_one (h0.symm.trans (hu.trans hc1))
  · left
    refine (measure_congr ?_).trans (measure_empty (μ := μ))
    filter_upwards [hconst] with U hu
    apply propext
    refine ⟨fun hU => ?_,fun hU => False.elim hU⟩
    have h1 : g U = 1 := Set.indicator_of_mem hU (fun _ => (1 : ℝ))
    exact False.elim (hc1 (hu.symm.trans h1))


theorem p4Q2PZ37BDA_joint (beta : ℝ) (hb : |beta| ≤ 1/6912) :
      ∃ (μ : Measure Cfg) (_hp : IsProbabilityMeasure μ) (D : Subalgebra ℝ Obs) (T : NNReal → Hil[μ] →L[ℝ] Hil[μ]), (∀ S : Finset IE, p4Q2PZ37AYY_singleKernel beta S ∘ₘ μ = μ) ∧ ∃ ht : ∀ a : Site, MeasurePreserving (Tr a) μ μ, (∀ a t x, T t (Vtr a (ht a) x) = Vtr a (ht a) (T t x)) ∧ (∀ (J F : Finset IE) (f g : Obs), Local J f → Local F g → ∀ a b : ℝ, 0 < a → 0 ≤ b → (∀ U, |f U| ≤ a) → (∀ U, |g U| ≤ b) → ∀ i : Fin 4, Est(μ,T,ht,J,F,f,g,a,b,i)) ∧ (∀ (p q : ClosedW) (i : Fin 4), Est(μ,T,ht,Supp p.val,Supp q.val,Coord p,Coord q,1,1,i)) ∧ (∀ (i : Fin 4) (x y : Hil[μ]), Tendsto (fun n : ℕ => ⟪Vtr (-Axis i n) (ht (-Axis i n)) y,x⟫_ℝ) atTop (𝓝 ((∫ X, x X ∂μ) * (∫ X, y X ∂μ))) ∧ Tendsto (fun n : ℕ => ⟪x,Vtr (Axis i n) (ht (Axis i n)) y⟫_ℝ) atTop (𝓝 ((∫ X, x X ∂μ) * (∫ X, y X ∂μ)))) ∧ (∀ (i : Fin 4) (x : Hil[μ]), Vtr (Axis i 1) (ht (Axis i 1)) x = x ↔ x = (∫ X, x X ∂μ) • I2[μ] 1) ∧ (∀ i : Fin 4, ∀ s : Set Cfg, MeasurableSet s → (Tr (Axis i 1) ⁻¹' s) =ᵐ[μ] s → μ s = 0 ∨ μ s = 1) ∧ ∃ hg : ∀ h : Site → G, MeasurePreserving (Gauge h) μ μ, (∃ C : Submodule ℝ Hil[μ], (Nontrivial C ∧ 0 < (∫ X, (Cent(μ) X)^2 ∂μ) ∧ ∃ x : Hil[μ], x ∈ C ∧ x ≠ 0 ∧ ∀ᵐ X ∂μ, x X = Cent(μ) X) ∧ IsClosed (C : Set Hil[μ]) ∧ (∀ x : Hil[μ], x ∈ C ↔ (∀ h : Site → G, Pull h (hg h) x = x) ∧ (∫ X, x X ∂μ) = 0) ∧ (∀ (i : Fin 4) (x y : Hil[μ]), x ∈ C → y ∈ C → Tendsto (fun n : ℕ => ⟪x,Vtr (Axis i n) (ht (Axis i n)) y⟫_ℝ) atTop (𝓝 0)) ∧ (∀ (i : Fin 4) (x : Hil[μ]), x ∈ C → Vtr (Axis i 1) (ht (Axis i 1)) x = x → x = 0) ∧ (∀ a x, Vtr a (ht a) x ∈ C ↔ x ∈ C) ∧ (∀ t x, x ∈ C → T t x ∈ C) ∧ ∃ B : NNReal → C →L[ℝ] C, (∀ t (x : C), (B t x).val = T t x.val) ∧ B 0 = 1 ∧ (∀ s t, B (s+t) = B s * B t) ∧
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
  obtain ⟨μ,hp,D,T,hi,ht,hcomm,h,hloop,hg,center,rest⟩ := p4Q2PZ37BCZ_joint beta hb
  letI : IsProbabilityMeasure μ := hp
  obtain ⟨C,hn,hc,hm,tail⟩ := center
  have hd := rest.2.2.2.1
  have de := rest.2.2.2.2.1
  have mx (i : Fin 4) := p4Q2PZ37BDA_mixing μ D ht de i (p4Q2PZ37BDA_local μ D T ht hd h i)
  have fx (i : Fin 4) := p4Q2PZ37BDA_fixed μ ht i (fun x y => (mx i x y).2)
  refine ⟨μ,hp,D,T,hi,ht,hcomm,h,hloop,mx,(fun i => (fx i).1),(fun i => (fx i).2),hg,⟨C,hn,hc,hm,?_,?_,tail⟩,rest⟩
  · intro i x y hx hy
    have hxy := (mx i x y).2
    rw [((hm x).mp hx).2,((hm y).mp hy).2,zero_mul] at hxy
    exact hxy
  · intro i x hx he
    have hfix := ((fx i).1 x).mp he
    rw [((hm x).mp hx).2,zero_smul] at hfix
    exact hfix

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDA_local
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDA_extend
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDA_dense
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDA_mixing
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDA_action
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDA_fixed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDA_joint
