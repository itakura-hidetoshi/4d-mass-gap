import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeHeatBathGaugeCovarianceV5_PZ37BCQ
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
local instance bcrProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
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

theorem p4Q2PZ37BCR_fixed (μ : Measure Cfg)
    (hg : ∀ h : Site → G, MeasurePreserving (Gauge h) μ μ) :
    ∃ K : Submodule ℝ Hil[μ], IsClosed (K : Set Hil[μ]) ∧
      ∀ x : Hil[μ], x ∈ K ↔ ∀ h : Site → G, Pull h (hg h) x = x := by
  let J := fun h : Site → G => Pull h (hg h)
  let K : Submodule ℝ Hil[μ] :=
    { carrier := {x | ∀ h, J h x = x}
      zero_mem' := fun h => map_zero (J h)
      add_mem' := by
        intro x y hx hy h
        exact (map_add (J h) x y).trans (congrArg₂ (· + ·) (hx h) (hy h))
      smul_mem' := by
        intro a x hx h
        exact (map_smul (J h) a x).trans (congrArg (fun z => a • z) (hx h)) }
  refine ⟨K,?_,fun _ => Iff.rfl⟩
  have eq : (K : Set Hil[μ]) = ⋂ h : Site → G, {x | J h x = x} := by
    ext x
    rw [Set.mem_iInter]
    exact Iff.rfl
  rw [eq]
  exact isClosed_iInter fun h => isClosed_eq (J h).continuous continuous_id

theorem p4Q2PZ37BCR_stable (μ : Measure Cfg)
    (hg : ∀ h : Site → G, MeasurePreserving (Gauge h) μ μ)
    (T : NNReal → Hil[μ] →L[ℝ] Hil[μ])
    (comm : ∀ (h : Site → G) (t : NNReal) (x : Hil[μ]), T t (Pull h (hg h) x) = Pull h (hg h) (T t x))
    (K : Submodule ℝ Hil[μ]) (hk : ∀ x : Hil[μ], x ∈ K ↔ ∀ h : Site → G, Pull h (hg h) x = x)
    (t : NNReal) (x : Hil[μ]) (hx : x ∈ K) : T t x ∈ K := by
  apply (hk _).mpr
  intro h
  rw [← comm, (hk x).mp hx h]

theorem p4Q2PZ37BCR_restrict (μ : Measure Cfg) (K : Submodule ℝ Hil[μ])
    (T : NNReal → Hil[μ] →L[ℝ] Hil[μ])
    (hs : ∀ t x, x ∈ K → T t x ∈ K)
    (hn : ∀ t, ‖T t‖ ≤ 1) (hz : T 0 = 1) (ha : ∀ s t, T (s+t) = T s * T t)
    (hc : ∀ x : Hil[μ], Continuous (fun t => T t x)) :
    ∃ B : NNReal → K →L[ℝ] K, (∀ t (x : K), (B t x).val = T t x.val) ∧
      B 0 = 1 ∧ (∀ s t, B (s+t) = B s * B t) ∧
      (∀ t, ‖B t‖ ≤ 1) ∧ (∀ x : K, Continuous (fun t => B t x)) := by
  let B := fun t : NNReal => ((T t).comp K.subtypeL).codRestrict K
    (fun x => hs t x.val x.property)
  refine ⟨B,fun _ _ => rfl,?_,?_,?_,?_⟩
  · apply ContinuousLinearMap.ext
    intro x
    apply Subtype.ext
    change T 0 x.val = x.val
    exact congrArg (fun op : Hil[μ] →L[ℝ] Hil[μ] => op x.val) hz
  · intro s t
    apply ContinuousLinearMap.ext
    intro x
    apply Subtype.ext
    change T (s+t) x.val = T s (T t x.val)
    exact congrArg (fun op : Hil[μ] →L[ℝ] Hil[μ] => op x.val) (ha s t)
  · intro t
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    change ‖T t x.val‖ ≤ 1 * ‖x.val‖
    exact ((T t).le_opNorm x.val).trans (mul_le_mul_of_nonneg_right (hn t) (norm_nonneg _))
  · intro x
    exact (hc x.val).subtype_mk (fun t => hs t x.val x.property)

theorem p4Q2PZ37BCR_symmetric (μ : Measure Cfg) (K : Submodule ℝ Hil[μ])
    (T : NNReal → Hil[μ] →L[ℝ] Hil[μ]) (B : NNReal → K →L[ℝ] K)
    (hb : ∀ t (x : K), (B t x).val = T t x.val)
    (hadj : ∀ t, (T t).adjoint = T t)
    (t : NNReal) (x y : K) : ⟪B t x,y⟫_ℝ = ⟪x,B t y⟫_ℝ := by
  change ⟪(B t x).val,y.val⟫_ℝ = ⟪x.val,(B t y).val⟫_ℝ
  rw [hb, hb, ← hadj t, ContinuousLinearMap.adjoint_inner_left, hadj]

theorem p4Q2PZ37BCR_energy (μ : Measure Cfg)
    (T : NNReal → Hil[μ] →L[ℝ] Hil[μ])
    (J : Hil[μ] →ₗᵢ[ℝ] Hil[μ]) (comm : ∀ t x, T t (J x) = J (T t x))
    (x : Hil[μ]) : (∀ n : ℕ, Q(T,J x,n) = Q(T,x,n)) ∧
      (BddAbove (Set.range fun n : ℕ => Q(T,J x,n)) ↔ BddAbove (Set.range fun n : ℕ => Q(T,x,n))) ∧
      En(T,J x) = En(T,x) := by
  have eq (n : ℕ) : Q(T,J x,n) = Q(T,x,n) := by
    rw [comm, ← map_sub, J.inner_map_map]
  exact ⟨eq,by simp only [eq],by simp only [eq]⟩

theorem p4Q2PZ37BCR_graph (μ : Measure Cfg)
    (T : NNReal → Hil[μ] →L[ℝ] Hil[μ])
    (J : Hil[μ] →ₗᵢ[ℝ] Hil[μ]) (comm : ∀ t x, T t (J x) = J (T t x))
    (x y : Hil[μ]) (h : RG(T,x,y)) : RG(T,J x,J y) := by
  refine (J.continuous.continuousAt.tendsto.comp h).congr ?_
  intro a
  change J (a⁻¹ • (T (Real.toNNReal a) x - x)) =
    a⁻¹ • (T (Real.toNNReal a) (J x) - J x)
  rw [map_smul, map_sub, comm]

theorem p4Q2PZ37BCR_joint (beta : ℝ) (hb : |beta| ≤ 1/6912) :
      ∃ (μ : Measure Cfg) (_hp : IsProbabilityMeasure μ) (D : Subalgebra ℝ Obs) (T : NNReal → Hil[μ] →L[ℝ] Hil[μ]), (∀ S : Finset IE, p4Q2PZ37AYY_singleKernel beta S ∘ₘ μ = μ) ∧ ∃ hg : ∀ h : Site → G, MeasurePreserving (Gauge h) μ μ,
      (∃ K : Submodule ℝ Hil[μ], IsClosed (K : Set Hil[μ]) ∧
        (∀ x : Hil[μ], x ∈ K ↔ ∀ h : Site → G, Pull h (hg h) x = x) ∧
        (∀ t x, x ∈ K → T t x ∈ K) ∧
        (∀ (p : Walk) (a : Site), Joins p a a → ∀ t : NNReal,
          T t (I2[μ] (⟨W p,(p4Q2PZ37BCO_observable p).1⟩ : Obs)) ∈ K) ∧
        ∃ B : NNReal → K →L[ℝ] K, (∀ t (x : K), (B t x).val = T t x.val) ∧
          B 0 = 1 ∧ (∀ s t, B (s+t) = B s * B t) ∧
          (∀ t, ‖B t‖ ≤ 1) ∧ (∀ x : K, Continuous (fun t => B t x)) ∧
          (∀ t (x y : K), ⟪B t x,y⟫_ℝ = ⟪x,B t y⟫_ℝ) ∧
          (∀ t (x : K), (∫ X, (B t x).val X ∂μ) = ∫ X, x.val X ∂μ) ∧
          (∀ t (x : K), NN μ x.val → NN μ (B t x).val) ∧
          (∀ t (x : K), (∫ X, x.val X ∂μ) = 0 →
            ‖B t x‖ ≤ Real.exp (-(1-72*|beta|)*(t : ℝ)) * ‖x‖ ∧
            ‖B t x‖ ≤ Real.exp (-95*(t : ℝ)/96) * ‖x‖)) ∧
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
  obtain ⟨μ,hp,D,T,hi,hg,comm,loops,hd,de,hn,hz,ha,hl,hc,ht,ho,hadj,hpos,hm,hcenter,hct,he,rest⟩ :=
    p4Q2PZ37BCQ_joint beta hb
  letI : IsProbabilityMeasure μ := hp
  obtain ⟨K,cl,hk⟩ := p4Q2PZ37BCR_fixed μ hg
  have hs := p4Q2PZ37BCR_stable μ hg T comm K hk
  obtain ⟨B,act,bz,ba,bn,bc⟩ := p4Q2PZ37BCR_restrict μ K T hs hn hz ha hc
  refine ⟨μ,hp,D,T,hi,hg,?_,comm,loops,hd,de,hn,hz,ha,hl,hc,ht,ho,hadj,hpos,hm,hcenter,hct,he,rest⟩
  refine ⟨K,cl,hk,hs,?_,B,act,bz,ba,bn,bc,p4Q2PZ37BCR_symmetric μ K T B act hadj,?_,?_,?_⟩
  · intro p a hp' t
    exact (hk _).mpr (fun h => loops p a hp' h t)
  · intro t x
    rw [act]
    exact hm t x.val
  · intro t x hx
    rw [act]
    exact hpos t x.val hx
  · intro t x hx
    change ‖(B t x).val‖ ≤ _ ∧ ‖(B t x).val‖ ≤ _
    rw [act]
    exact ⟨(he t x.val hx).1,(he t x.val hx).2.1⟩

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCR_fixed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCR_stable
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCR_restrict
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCR_symmetric
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCR_energy
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCR_graph
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCR_joint
