import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeGibbsGaugeInvarianceV5_PZ37BCP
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
local instance bcqProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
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

theorem p4Q2PZ37BCQ_pull (h : Site → G) {μ ν : Measure Cfg}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (m : MeasurePreserving (Gauge h) μ ν) (f : Obs) :
    Pull h m (I2[ν] f) = I2[μ] (PB h f) := by
  apply Lp.ext
  have a := ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) (μ := ν) (𝕜 := ℝ) f
  filter_upwards [Lp.coeFn_compMeasurePreserving (I2[ν] f) m,
    m.quasiMeasurePreserving.ae_eq a,
    ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) (μ := μ) (𝕜 := ℝ) (PB h f)]
    with X hx hy hz
  exact hx.trans (hy.trans hz.symm)

theorem p4Q2PZ37BCQ_inverse (μ : Measure Cfg)
    (hg : ∀ h : Site → G, MeasurePreserving (Gauge h) μ μ)
    (h : Site → G) (x : Hil[μ]) :
    Pull h (hg h) (Pull h⁻¹ (hg h⁻¹) x) = x := by
  have a := Lp.coeFn_compMeasurePreserving x (hg h⁻¹)
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving (Pull h⁻¹ (hg h⁻¹) x) (hg h),
    (hg h).quasiMeasurePreserving.ae_eq a] with X hx hy
  have eq : Gauge h⁻¹ (Gauge h X) = X := by
    funext e
    simp only [Pi.inv_apply, inv_inv]
    group
  exact hx.trans (hy.trans (congrArg (fun Y => x Y) eq))

theorem p4Q2PZ37BCQ_local (h : Site → G) (f : Obs) (F : Finset IE)
    (hf : Local F f) : Local F (PB h f) := by
  intro A B hab
  apply hf (Gauge h A) (Gauge h B)
  intro e he
  exact congrArg (fun z => h e.1 * z * (h (Tip e))⁻¹) (hab e he)

theorem p4Q2PZ37BCQ_refresh (b : ℝ) (D S : Finset IE) (d : D ⊆ S)
    (h : Site → G) (A : Cfg) (x : Hil[Single b S (Gauge h A)]) :
    Pull h (p4Q2PZ37BCP_finite b S h A) (RefL b D S d (Gauge h A) x) =
    RefL b D S d A (Pull h (p4Q2PZ37BCP_finite b S h A) x) := by
  let J := Pull h (p4Q2PZ37BCP_finite b S h A)
  have hd : DenseRange (I2[Single b S (Gauge h A)] : Obs →L[ℝ] Hil[Single b S (Gauge h A)]) :=
    ContinuousMap.toLp_denseRange ℝ _ ℝ (by norm_num)
  have hc : IsClosed {u | J (RefL b D S d (Gauge h A) u) = RefL b D S d A (J u)} :=
    isClosed_eq (J.continuous.comp (RefL b D S d (Gauge h A)).continuous)
      ((RefL b D S d A).continuous.comp J.continuous)
  refine closure_minimal ?_ hc (hd x)
  rintro _ ⟨f,rfl⟩
  change J (RefL b D S d (Gauge h A) (I2[Single b S (Gauge h A)] f)) =
    RefL b D S d A (J (I2[Single b S (Gauge h A)] f))
  have jp (g : Obs) : J (I2[Single b S (Gauge h A)] g) = I2[Single b S A] (PB h g) := p4Q2PZ37BCQ_pull h (p4Q2PZ37BCP_finite b S h A) g
  rw [p4Q2PZ37AZS_refresh_toLp, jp, jp, p4Q2PZ37AZS_refresh_toLp]
  apply congrArg (I2[Single b S A])
  ext U
  change (∫ V, f V ∂Single b D (Gauge h U)) = ∫ V, f (Gauge h V) ∂Single b D U
  rw [p4Q2PZ37AYY_single_expectation b D (Gauge h U) f f.continuous,
    p4Q2PZ37AYY_single_expectation b D U (fun V => f (Gauge h V)) (PB h f).continuous]
  exact (p4Q2PZ37BCP_conditional b D h U f f.continuous).symm

theorem p4Q2PZ37BCQ_finite (b : ℝ) (S : Finset IE) (h : Site → G)
    (A : Cfg) (t : ℝ) (x : Hil[Single b S (Gauge h A)]) :
    Pull h (p4Q2PZ37BCP_finite b S h A) (T2 b S (Gauge h A) t x) =
    T2 b S A t (Pull h (p4Q2PZ37BCP_finite b S h A) x) := by
  let J := (Pull h (p4Q2PZ37BCP_finite b S h A)).toContinuousLinearMap
  refine p4Q2PZ37BAA_exp_intertwine (t • Gen b S (Gauge h A)) (t • Gen b S A) J ?_ x
  intro u
  simp only [ContinuousLinearMap.smul_apply, map_smul, p4Q2PZ37BAA_generator_split,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, map_sub,
    p4Q2PZ37BAA_refreshSum, ContinuousLinearMap.sum_apply, map_sum]
  have aux (e : S) : J (RefL b {e.val} S (Finset.singleton_subset_iff.mpr e.property) (Gauge h A) u) =
      RefL b {e.val} S (Finset.singleton_subset_iff.mpr e.property) A (J u) :=
    p4Q2PZ37BCQ_refresh b _ S _ h A u
  simp only [aux]

theorem p4Q2PZ37BCQ_commute (beta : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (D : Subalgebra ℝ Obs) (T : NNReal → Hil[μ] →L[ℝ] Hil[μ])
    (hg : ∀ h : Site → G, MeasurePreserving (Gauge h) μ μ)
    (hd : ∀ f : Obs, f ∈ D ↔ ∃ F : Finset IE, Local F f)
    (de : DenseRange (fun f : D => I2[μ] f.val))
    (ht : ∀ (t : NNReal) (f g : D) (S : ℕ → Finset IE) (A : ℕ → Cfg),
      (∀ U : Finset IE, ∀ᶠ n in atTop, U ⊆ S n) →
      Tendsto (fun n => Pair beta t (S n) (A n) f.val g.val) atTop
        (𝓝 ⟪I2[μ] g.val,T t (I2[μ] f.val)⟫_ℝ))
    (h : Site → G) (t : NNReal) (x : Hil[μ]) :
    T t (Pull h (hg h) x) = Pull h (hg h) (T t x) := by
  let J := Pull h (hg h)
  have mem (f : D) : PB h f.val ∈ D := by
    obtain ⟨F,hf⟩ := (hd f.val).mp f.property
    exact (hd _).mpr ⟨F,p4Q2PZ37BCQ_local h f.val F hf⟩
  let P : D → D := fun f => ⟨PB h f.val,mem f⟩
  have jp (f : D) : J (I2[μ] f.val) = I2[μ] (P f).val := p4Q2PZ37BCQ_pull h (hg h) f.val
  obtain ⟨S,_,hs⟩ := p4Q2PZ37BBV_exhaust
  let A : ℕ → Cfg := fun _ => 1
  have pair (f g : D) :
      ⟪J (I2[μ] g.val),T t (J (I2[μ] f.val))⟫_ℝ =
      ⟪J (I2[μ] g.val),J (T t (I2[μ] f.val))⟫_ℝ := by
    rw [J.inner_map_map, jp, jp]
    refine tendsto_nhds_unique (ht t (P f) (P g) S A hs)
      ((ht t f g S (fun n => Gauge h (A n)) hs).congr ?_)
    intro n
    let K := Pull h (p4Q2PZ37BCP_finite beta (S n) h (A n))
    have kp (u : D) : K (I2[Single beta (S n) (Gauge h (A n))] u.val) =
        I2[Single beta (S n) (A n)] (P u).val :=
      p4Q2PZ37BCQ_pull h (p4Q2PZ37BCP_finite beta (S n) h (A n)) u.val
    have kt (u : Hil[Single beta (S n) (Gauge h (A n))]) :
        K (T2 beta (S n) (Gauge h (A n)) t u) = T2 beta (S n) (A n) t (K u) :=
      p4Q2PZ37BCQ_finite beta (S n) h (A n) t u
    change ⟪I2[Single beta (S n) (Gauge h (A n))] g.val,
      T2 beta (S n) (Gauge h (A n)) t (I2[Single beta (S n) (Gauge h (A n))] f.val)⟫_ℝ =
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
  have hy := allY (Pull h⁻¹ (hg h⁻¹) y)
  have inv : J (Pull h⁻¹ (hg h⁻¹) y) = y := p4Q2PZ37BCQ_inverse μ hg h y
  rw [inv] at hy
  exact hy

theorem p4Q2PZ37BCQ_joint (beta : ℝ) (hb : |beta| ≤ 1/6912) :
      ∃ (μ : Measure Cfg) (_hp : IsProbabilityMeasure μ) (D : Subalgebra ℝ Obs) (T : NNReal → Hil[μ] →L[ℝ] Hil[μ]), (∀ S : Finset IE, p4Q2PZ37AYY_singleKernel beta S ∘ₘ μ = μ) ∧ ∃ hg : ∀ h : Site → G, MeasurePreserving (Gauge h) μ μ,
      (∀ (h : Site → G) (t : NNReal) (x : Hil[μ]), T t (Pull h (hg h) x) = Pull h (hg h) (T t x)) ∧
      (∀ (p : Walk) (a : Site), Joins p a a → ∀ (h : Site → G) (t : NNReal),
        Pull h (hg h) (T t (I2[μ] (⟨W p,(p4Q2PZ37BCO_observable p).1⟩ : Obs))) =
          T t (I2[μ] (⟨W p,(p4Q2PZ37BCO_observable p).1⟩ : Obs))) ∧ (∀ f : Obs, f ∈ D ↔ ∃ F : Finset IE, Local F f) ∧ DenseRange (fun f : D => I2[μ] f.val) ∧ (∀ t, ‖T t‖ ≤ 1) ∧ T 0 = 1 ∧ (∀ s t, T (s+t) = T s * T t) ∧ (∀ (J : Finset IE) (f : D), Local J f.val → ∀ s t : NNReal, ‖T s (I2[μ] f.val) - T t (I2[μ] f.val)‖ ≤ (J.card : ℝ) * (2 * ‖I2[μ] f.val‖) * ‖(s : ℝ) - (t : ℝ)‖) ∧ (∀ x : Hil[μ], Continuous (fun t => T t x)) ∧
      (∀ (t : NNReal) (f g : D) (S : ℕ → Finset IE) (A : ℕ → Cfg), (∀ U : Finset IE, ∀ᶠ n in atTop, U ⊆ S n) → Tendsto (fun n => Pair beta t (S n) (A n) f.val g.val) atTop (𝓝 ⟪I2[μ] g.val,T t (I2[μ] f.val)⟫_ℝ)) ∧ (∀ t, T t (I2[μ] 1) = I2[μ] 1) ∧ (∀ t, (T t).adjoint = T t) ∧ (∀ (t : NNReal) (x : Hil[μ]), NN μ x → NN μ (T t x)) ∧ (∀ (t : NNReal) (x : Hil[μ]), (∫ X, T t x X ∂μ) = ∫ X, x X ∂μ) ∧
      (∀ (t : NNReal) (x : Hil[μ]), (∫ X, x X ∂μ) = 0 → (∫ X, T t x X ∂μ) = 0) ∧ (∀ f g : Obs, Continuous (fun t => ⟪I2[μ] g,T t (I2[μ] f)⟫_ℝ - (∫ X, f X ∂μ) * (∫ X, g X ∂μ))) ∧ (∀ (t : NNReal) (x : Hil[μ]), (∫ X, x X ∂μ) = 0 → ‖T t x‖ ≤ Real.exp (-(1-72*|beta|)*(t : ℝ)) * ‖x‖ ∧ ‖T t x‖ ≤ Real.exp (-95*(t : ℝ)/96) * ‖x‖ ∧ (1-Real.exp (-(1-72*|beta|)*(t : ℝ)))*‖x‖^2 ≤ ⟪x,x-T t x⟫_ℝ) ∧ (∀ (J F : Finset IE) (f g : D), Local J f.val → Local F g.val → ∀ a b : ℝ, 0 < a → 0 ≤ b → (∀ U, |f.val U| ≤ a) → (∀ U, |g.val U| ≤ b) →
      ∀ (t : NNReal) (k : ℕ), 0 < k → Disjoint (Ball F (k-1)) J → Cost μ f.val a ≤ Real.log 2 ∧ |⟪I2[μ] g.val,T t (I2[μ] f.val)⟫_ℝ - (∫ X, f.val X ∂μ) * (∫ X, g.val X ∂μ)| ≤ min (‖I2[μ] g.val‖ * (Real.exp (-(1-72*|beta|)*(t : ℝ)) * ‖I2[μ] f.val‖)) (Amp J F a b (Cost μ f.val a) * Real.exp (-(7/80 : ℝ)*(t : ℝ) - (7/23040 : ℝ)*(k : ℝ)))) ∧ ∃ V : Submodule ℝ Hil[μ], Dense (V : Set Hil[μ]) ∧
      (∀ x, x ∈ V ↔ BddAbove (Set.range fun n : ℕ => Q(T,x,n))) ∧ (∀ x ∈ V, 0 ≤ En(T,x) ∧ Tendsto (fun n : ℕ => Q(T,x,n)) atTop (𝓝 En(T,x))) ∧ (∀ x ∈ V, ∀ a : ℝ, En(T,a • x) = a^2 * En(T,x)) ∧ (∀ x ∈ V, ∀ y ∈ V, En(T,x+y) + En(T,x-y) = 2*En(T,x) + 2*En(T,y)) ∧ (∀ b : ℝ, IsClosed {x : Hil[μ] | x ∈ V ∧ En(T,x) ≤ b}) ∧
      (∀ x y : Hil[μ], RG(T,x,y) → x ∈ V ∧ En(T,x) = ⟪x,-y⟫_ℝ) ∧ (∀ x ∈ V, I2[μ] 1 - Lp.posPart (I2[μ] 1 - Lp.posPart x) ∈ V ∧ En(T,I2[μ] 1 - Lp.posPart (I2[μ] 1 - Lp.posPart x)) ≤ En(T,x)) ∧ (∀ x ∈ V, (1-72*|beta|)*‖x - (∫ X, x X ∂μ) • I2[μ] 1‖^2 ≤ En(T,x) ∧ ‖x - (∫ X, x X ∂μ) • I2[μ] 1‖^2 ≤ (96/95)*En(T,x)) ∧ (∀ x y : Hil[μ], (∀ᵐ X ∂μ, x X = Real.exp (y X)) →
      (∀ t : NNReal, (1-Rate(t))*Ent μ (fun X => x X) ≤ ⟪y,x - T t x⟫_ℝ) ∧ (x ∈ V → y ∈ V → (7/20)*Ent μ (fun X => x X) ≤ (En(T,x+y) - En(T,x-y))/4)) ∧ (∀ (x : Hil[μ]), NN μ x → ∀ t : NNReal, Ent μ (fun X => T t x X) ≤ Rate(t)*Ent μ (fun X => x X)) ∧
      ∃ S : NNReal → L μ →L[ℝ] L μ, (∀ t v, S t (Embed μ v) = Embed μ (T t v)) ∧ (∀ t (F : L μ →L[ℝ] L μ), (∀ v, F (Embed μ v) = Embed μ (T t v)) → S t = F) ∧ S 0 = 1 ∧ (∀ s t, S (s+t) = S s * S t) ∧
      (∀ t u, ‖S t u‖ ≤ ‖u‖) ∧ (∀ t u, (∫ U, S t u U ∂μ) = ∫ U, u U ∂μ) ∧ (∀ t u, 0 ≤ u → 0 ≤ S t u) ∧ (∀ t, S t (Embed μ (I2[μ] 1)) = Embed μ (I2[μ] 1)) ∧ (∀ u : L μ, 0 ≤ u → Integrable (fun X => Psi (u X)) μ → ∀ t : NNReal, Integrable (fun X => Psi (S t u X)) μ ∧
      Ent μ (fun X => S t u X) ≤ Rate(t)*Ent μ (fun X => u X) ∧ ((∫ U, u U ∂μ) = 1 → (∫ U, |S t u U - 1| ∂μ) ≤ Real.sqrt (2*Ent μ (fun U => u U))*Real.exp (-(7/40 : ℝ)*(t : ℝ)) ∧ ∀ (F : Finset IE) (d : ℕ) (O : Obs) (M : ℝ), 0 ≤ M → (∀ U, |O U| ≤ M) → Local F O →
      |(∫ U, S t u U * R beta (Ball F d) O U ∂μ) - (∫ U, O U ∂μ)| ≤ ((2*M*(F.card : ℝ)) * ((qβ beta)^d * qβ beta / (1-qβ beta))) * (Real.sqrt (2*Ent μ (fun U => u U))*Real.exp (-(7/40 : ℝ)*(t : ℝ))))) ∧
      ∀ (p q : Walk) (a b : Site), Joins p a a → Joins q b b → ∃ f g : D, (∀ U, f.val U = W p U) ∧ (∀ U, g.val U = W q U) ∧
      (∀ h : Site → G, ∀ U, f.val (Gauge h U) = f.val U ∧ g.val (Gauge h U) = g.val U) ∧ (∀ (t : NNReal) (k : ℕ), 0 < k → Disjoint (Ball (Supp q) (k-1)) (Supp p) →
      Cost μ f.val 1 ≤ Real.log 2 ∧ |⟪I2[μ] g.val,T t (I2[μ] f.val)⟫_ℝ - (∫ X, f.val X ∂μ) * (∫ X, g.val X ∂μ)| ≤
      min (‖I2[μ] g.val‖ * (Real.exp (-(1-72*|beta|)*(t : ℝ)) * ‖I2[μ] f.val‖)) (Amp (Supp p) (Supp q) 1 1 (Cost μ f.val 1) * Real.exp (-(7/80 : ℝ)*(t : ℝ) - (7/23040 : ℝ)*(k : ℝ)))) ∧
      ∀ (u : L μ), 0 ≤ u → Integrable (fun X => Psi (u X)) μ → (∫ U, u U ∂μ) = 1 → ∀ (t : NNReal) (d : ℕ), |(∫ U, S t u U * R beta (Ball (Supp q) d) g.val U ∂μ) - (∫ U, g.val U ∂μ)| ≤
      ((2*1*((Supp q).card : ℝ)) * ((qβ beta)^d * qβ beta / (1-qβ beta))) * (Real.sqrt (2*Ent μ (fun U => u U))*Real.exp (-(7/40 : ℝ)*(t : ℝ))) := by
  obtain ⟨μ,hp,D,T,hi,hg,hd,de,hn,hz,ha,hl,hc,ht,rest⟩ := p4Q2PZ37BCP_joint beta hb
  letI : IsProbabilityMeasure μ := hp
  have comm := p4Q2PZ37BCQ_commute beta μ D T hg hd de ht
  refine ⟨μ,hp,D,T,hi,hg,comm,?_,hd,de,hn,hz,ha,hl,hc,ht,rest⟩
  intro p a hp' h t
  let f : Obs := ⟨W p,(p4Q2PZ37BCO_observable p).1⟩
  have eq : PB h f = f := ContinuousMap.ext (p4Q2PZ37BCO_closed p a hp' h)
  rw [← comm, p4Q2PZ37BCQ_pull h (hg h) f, eq]

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCQ_pull
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCQ_inverse
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCQ_local
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCQ_refresh
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCQ_finite
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCQ_commute
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCQ_joint
