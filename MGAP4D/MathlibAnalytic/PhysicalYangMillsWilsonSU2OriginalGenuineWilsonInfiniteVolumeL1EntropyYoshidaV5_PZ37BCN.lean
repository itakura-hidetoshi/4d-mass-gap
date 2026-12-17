import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeEntropyDecayV5_PZ37BCM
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
local instance bcnProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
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

theorem p4Q2PZ37BCN_order (mu : Measure Cfg) (T : Hil[mu] →L[ℝ] Hil[mu])
    (hp : ∀ u, NN mu u → NN mu (T u)) (v w : Hil[mu])
    (h : ∀ᵐ U ∂mu, v U ≤ w U) : ∀ᵐ U ∂mu, T v U ≤ T w U := by
  have hn : NN mu (w-v) := by
    filter_upwards [Lp.coeFn_sub w v,h] with U hU hle
    change 0 ≤ (w-v) U
    rw [show (w-v) U = w U-v U from hU]
    exact sub_nonneg.mpr hle
  have k := hp _ hn
  rw [map_sub] at k
  filter_upwards [Lp.coeFn_sub (T w) (T v),k] with U hU hP
  change 0 ≤ (T w-T v) U at hP
  rw [show (T w-T v) U = T w U-T v U from hU] at hP
  exact sub_nonneg.mp hP

theorem p4Q2PZ37BCN_contract (mu : Measure Cfg) [IsProbabilityMeasure mu]
    (T : Hil[mu] →L[ℝ] Hil[mu]) (pos : ∀ u, NN mu u → NN mu (T u))
    (mass : ∀ u, (∫ U, T u U ∂mu) = ∫ U, u U ∂mu) (u : Hil[mu]) :
    ‖Embed mu (T u)‖ ≤ ‖Embed mu u‖ := by
  rw [p4Q2PZ37BAY_inclusion_apply,p4Q2PZ37BAY_inclusion_apply,p4Q2PZ37BAX_toL1_norm,p4Q2PZ37BAX_toL1_norm]
  let w := Abs mu u
  have hpos : ∀ᵐ U ∂mu, u U ≤ w U := by
    filter_upwards [p4Q2PZ37BAX_absL2_ae mu u] with U hU
    change w U = |u U| at hU
    rw [hU]
    exact le_abs_self _
  have hneg : ∀ᵐ U ∂mu, (-u) U ≤ w U := by
    filter_upwards [p4Q2PZ37BAX_absL2_ae mu u, Lp.coeFn_neg u] with U hU hn
    change w U = |u U| at hU
    change (-u) U = -u U at hn
    rw [hn,hU]
    exact neg_le_abs _
  have hp := p4Q2PZ37BCN_order mu T pos u w hpos
  have hm := p4Q2PZ37BCN_order mu T pos (-u) w hneg
  rw [map_neg] at hm
  have hi : Integrable (fun U => T u U) mu := (Lp.memLp (T u)).integrable (by norm_num)
  have hw : Integrable (fun U => T w U) mu := (Lp.memLp (T w)).integrable (by norm_num)
  calc
    (∫ U, ‖T u U‖ ∂mu) ≤ ∫ U, T w U ∂mu := by
      apply integral_mono_ae hi.norm hw
      filter_upwards [hp,hm,Lp.coeFn_neg (T u)] with U hP hM hN
      change (-T u) U = -(T u U) at hN
      rw [hN] at hM
      rw [Real.norm_eq_abs]
      exact abs_le.mpr ⟨by linarith only [hM],hP⟩
    _ = ∫ U, w U ∂mu := mass w
    _ = ∫ U, ‖u U‖ ∂mu := by
      apply integral_congr_ae
      filter_upwards [p4Q2PZ37BAX_absL2_ae mu u] with U hU
      rw [Real.norm_eq_abs]
      exact hU

theorem p4Q2PZ37BCN_extend (mu : Measure Cfg) [IsProbabilityMeasure mu]
    (T : Hil[mu] →L[ℝ] Hil[mu]) (pos : ∀ u, NN mu u → NN mu (T u))
    (mass : ∀ u, (∫ U, T u U ∂mu) = ∫ U, u U ∂mu) :
    ∃ S : L mu →L[ℝ] L mu, (∀ v, S (Embed mu v) = Embed mu (T v)) ∧
      (∀ u, ‖S u‖ ≤ ‖u‖) ∧ (∀ u, (∫ U, S u U ∂mu) = ∫ U, u U ∂mu) ∧
      (∀ u, 0 ≤ u → 0 ≤ S u) ∧
      ∀ F : L mu →L[ℝ] L mu, (∀ v, F (Embed mu v) = Embed mu (T v)) → S = F := by
  let f := (Embed mu).comp T.toLinearMap
  let S := f.extendOfNorm (Embed mu)
  have bd (v : Hil[mu]) : ‖f v‖ ≤ 1 * ‖Embed mu v‖ := by
    rw [one_mul]
    exact p4Q2PZ37BCN_contract mu T pos mass v
  have agree (v : Hil[mu]) : S (Embed mu v) = Embed mu (T v) := by
    apply LinearMap.extendOfNorm_eq (p4Q2PZ37BAY_inclusion_dense mu)
    exact ⟨1,bd⟩
  have bound (u : L mu) : ‖S u‖ ≤ ‖u‖ := by
    simpa only [one_mul] using (LinearMap.norm_extendOfNorm_apply_le (f := f)
      (p4Q2PZ37BAY_inclusion_dense mu) 1 bd u)
  have mean (u : L mu) : (∫ U, S u U ∂mu) = ∫ U, u U ∂mu := by
    let I : L mu → ℝ := fun v => ∫ U, v U ∂mu
    have hI : Continuous I := continuous_integral
    change I (S u) = I u
    refine (p4Q2PZ37BAY_inclusion_dense mu).induction_on u (isClosed_eq (hI.comp S.continuous) hI) ?_
    intro v
    rw [agree]
    change (∫ U, Embed mu (T v) U ∂mu) = ∫ U, Embed mu v U ∂mu
    rw [p4Q2PZ37BAZ_inclusion_integral,p4Q2PZ37BAZ_inclusion_integral,mass]
  refine ⟨S,agree,bound,mean,?_,?_⟩
  · intro u hu
    let v := S u
    have hnn : 0 ≤ᵐ[mu] u := (Lp.coeFn_nonneg u).2 hu
    have huNorm : ‖u‖ = ∫ U, u U ∂mu := by
      rw [L1.norm_eq_integral_norm]
      apply integral_congr_ae
      filter_upwards [hnn] with U hU
      exact Real.norm_of_nonneg hU
    have hm : (∫ U, v U ∂mu) = ∫ U, u U ∂mu :=
      mean u
    have hi : Integrable (fun U => v U) mu := L1.integrable_coeFn v
    have hle : (fun U => v U) ≤ᵐ[mu] (fun U => ‖v U‖) :=
      Eventually.of_forall fun U => by
        change v U ≤ ‖v U‖
        rw [Real.norm_eq_abs]
        exact le_abs_self _
    have hforward := integral_mono_ae hi hi.norm hle
    have hback : (∫ U, ‖v U‖ ∂mu) ≤ ∫ U, v U ∂mu := by
      rw [← L1.norm_eq_integral_norm v, hm, ← huNorm]
      exact bound u
    have he := (integral_eq_iff_of_ae_le hi hi.norm hle).mp
      (le_antisymm hforward hback)
    apply (Lp.coeFn_nonneg v).1
    filter_upwards [he] with U hU
    calc
      0 ≤ ‖v U‖ := norm_nonneg _
      _ = v U := hU.symm
  · intro F hF
    apply LinearMap.extendOfNorm_unique (p4Q2PZ37BAY_inclusion_dense mu) 1
    · exact bd
    · apply LinearMap.ext
      intro v
      exact hF v

theorem p4Q2PZ37BCN_entropy (mu : Measure Cfg) [IsProbabilityMeasure mu]
    (T : Hil[mu] →L[ℝ] Hil[mu]) (S : L mu →L[ℝ] L mu) (t : NNReal)
    (pos : ∀ u, NN mu u → NN mu (T u))
    (agree : ∀ v, S (Embed mu v) = Embed mu (T v))
    (mass : ∀ u, (∫ U, S u U ∂mu) = ∫ U, u U ∂mu)
    (nonneg : ∀ u, 0 ≤ u → 0 ≤ S u)
    (decay : ∀ v, NN mu v → Ent mu (fun X => T v X) ≤ Rate(t)*Ent mu (fun X => v X))
    (u : L mu) (hu : 0 ≤ u) (hp : Integrable (fun U => Psi (u U)) mu) :
    Integrable (fun U => Psi (S u U)) mu ∧
      Ent mu (fun U => S u U) ≤ Rate(t)*Ent mu (fun U => u U) := by
  obtain ⟨v,hv,hL,hEnt⟩ := p4Q2PZ37BBC_truncation_approximation mu u hu hp
  let g (n : ℕ) : L mu := S (Embed mu (v n))
  let z : L mu := S u
  have hgae (n : ℕ) : (fun U => g n U) =ᵐ[mu] (fun U => T (v n) U) := by
    change (fun U => S (Embed mu (v n)) U) =ᵐ[mu] _
    rw [agree,p4Q2PZ37BAY_inclusion_apply]
    exact p4Q2PZ37BAY_toL1_ae mu _
  have hNN (n : ℕ) : NN mu (T (v n)) :=
    pos _ (hv n)
  have hg0 (n : ℕ) : 0 ≤ g n := by
    apply (Lp.coeFn_nonneg (g n)).1
    filter_upwards [hgae n,hNN n] with U h1 h2
    rw [h1]
    exact h2
  have hgi (n : ℕ) : Integrable (fun U => Psi (g n U)) mu :=
    (p4Q2PZ37BBC_psi_L2_integrable mu _ (hNN n)).congr ((hgae n).symm.fun_comp Psi)
  have hz0 : 0 ≤ z := nonneg u hu
  have hg : Tendsto g atTop (𝓝 z) :=
    (S).continuous.continuousAt.tendsto.comp hL
  let k : ℝ := Real.exp (-(7 / 20 : ℝ)*(t : ℝ))
  let c (n : ℕ) := k * Ent mu (fun U => v n U) + Psi (∫ U, g n U ∂mu)
  let C := k * Ent mu (fun U => u U) + Psi (∫ U, z U ∂mu)
  have hI : Continuous (fun w : L mu => ∫ U, w U ∂mu) := continuous_integral
  have hc : Tendsto c atTop (𝓝 C) :=
    (tendsto_const_nhds.mul hEnt).add
      (p4Q2PZ37BBC_psi_continuous.continuousAt.tendsto.comp (hI.continuousAt.tendsto.comp hg))
  have hbound (n : ℕ) : (∫ U, Psi (g n U) ∂mu) ≤ c n := by
    have h := decay (v n) (hv n)
    have he := p4Q2PZ37BBC_entropy_congr mu _ _ (hgae n)
    rw [← he] at h
    rw [p4Q2PZ37BBC_entropy_corrected mu (fun U => g n U)
      (L1.integrable_coeFn (g n)) (hgi n)] at h
    change (∫ U, Psi (g n U) ∂mu) - Psi (∫ U, g n U ∂mu) ≤
      k * Ent mu (fun U => v n U) at h
    dsimp [c]
    linarith only [h]
  obtain ⟨hzi,hzbound⟩ := p4Q2PZ37BBC_psi_fatou_bound mu g z hz0 hg hg0 hgi c C hc hbound
  have hm : (∫ U, z U ∂mu) = ∫ U, u U ∂mu :=
    mass u
  refine ⟨hzi,?_⟩
  change Ent mu (fun U => z U) ≤ k * Ent mu (fun U => u U)
  rw [p4Q2PZ37BBC_entropy_corrected mu (fun U => z U) (L1.integrable_coeFn z) hzi]
  change (∫ U, Psi (z U) ∂mu) ≤ k * Ent mu (fun U => u U) + Psi (∫ U, z U ∂mu) at hzbound
  -- The target inequality retains the input entropy; the mass correction is
  -- explicitly conserved by the extension (hm), including for unnormalized input.
  rw [hm] at hzbound ⊢
  linarith only [hzbound]

theorem p4Q2PZ37BCN_pinsker (mu : Measure Cfg) [IsProbabilityMeasure mu]
    (u v : L mu) (hv : 0 ≤ v) (hm : (∫ U, v U ∂mu) = 1)
    (hi : Integrable (fun U => Psi (v U)) mu) (t : NNReal)
    (hd : Ent mu (fun U => v U) ≤ Rate(t)*Ent mu (fun U => u U)) :
    (∫ U, |v U - 1| ∂mu) ≤ Real.sqrt (2*Ent mu (fun U => u U))*Real.exp (-(7/40 : ℝ)*(t : ℝ)) := by
  rw [← p4Q2PZ37BBD_half_rate]
  exact (p4Q2PZ37BBD_normalized_pinsker _ _ hv hm hi).trans
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hd (by norm_num)))

theorem p4Q2PZ37BCN_ball (beta : ℝ) (mu : Measure Cfg) [IsProbabilityMeasure mu]
    (hi : ∀ D : Finset IE, p4Q2PZ37AYY_singleKernel beta D ∘ₘ mu = mu)
    (v : L mu) (hm : (∫ U, v U ∂mu) = 1)
    (F : Finset IE) (d : ℕ) (hq : qβ beta < 1)
    (O : Obs) (M : ℝ) (hM : 0 ≤ M) (hO : ∀ U, |O U| ≤ M) (hloc : Local F O) :
    |(∫ U, v U * R beta (Ball F d) O U ∂mu) - (∫ U, O U ∂mu)| ≤
      ((2*M*(F.card : ℝ)) * ((qβ beta)^d * qβ beta / (1-qβ beta))) *
        (∫ U, |v U - 1| ∂mu) := by
  let D := Ball F d
  have hF : F ⊆ D := p4Q2PZ37AZG_ball_mono F 0 d (Nat.zero_le d)
  have hk := (p4Q2PZ37BBZ_integrate beta D mu O
    (by rw [hi D]; exact O.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).1
  have he := (p4Q2PZ37BBZ_invariant beta mu D).mp (hi D) O
  let b := (2*M) * ∑ _e ∈ F, (qβ beta)^d * qβ beta / (1-qβ beta)
  have bound (U : Cfg) : |R beta D O U - (∫ V, O V ∂mu)| ≤ b := by
    have hc : Integrable (fun _ : Cfg => R beta D O U) mu := integrable_const _
    have hu : (∫ V, R beta D O U - R beta D O V ∂mu) =
        R beta D O U - (∫ V, O V ∂mu) := by
      rw [integral_sub hc hk,he,integral_const,probReal_univ,one_smul]
    rw [← hu,← Real.norm_eq_abs]
    calc
      _ ≤ ∫ _ : Cfg, b ∂mu := by
        apply norm_integral_le_of_norm_le (integrable_const b)
        filter_upwards [] with V
        rw [Real.norm_eq_abs]
        exact p4Q2PZ37AZF_refresh_oscillation beta D F hq hF O O.continuous M hM hO hloc
          (fun _ => d) (p4Q2PZ37AZG_ball_boundary_nonreach F d) U V
      _ = b := by rw [integral_const,probReal_univ,one_smul]
  apply le_trans (p4Q2PZ37BBE_centered_test mu (fun U => v U) (R beta D O)
    (L1.integrable_coeFn v) hm hk _ b he bound).2
  unfold b
  rw [Finset.sum_const,nsmul_eq_mul]
  exact le_of_eq (by ring)

theorem p4Q2PZ37BCN_joint (beta : ℝ) (hb : |beta| ≤ 1/6912) :
    ∃ (μ : Measure Cfg) (_hp : IsProbabilityMeasure μ) (D : Subalgebra ℝ Obs) (T : NNReal → Hil[μ] →L[ℝ] Hil[μ]),
      (∀ S : Finset IE, p4Q2PZ37AYY_singleKernel beta S ∘ₘ μ = μ) ∧
      (∀ f : Obs, f ∈ D ↔ ∃ F : Finset IE, Local F f) ∧ DenseRange (fun f : D => I2[μ] f.val) ∧ (∀ t, ‖T t‖ ≤ 1) ∧ T 0 = 1 ∧ (∀ s t, T (s+t) = T s * T t) ∧
      (∀ (J : Finset IE) (f : D), Local J f.val → ∀ s t : NNReal, ‖T s (I2[μ] f.val) - T t (I2[μ] f.val)‖ ≤ (J.card : ℝ) * (2 * ‖I2[μ] f.val‖) * ‖(s : ℝ) - (t : ℝ)‖) ∧ (∀ x : Hil[μ], Continuous (fun t => T t x)) ∧
      (∀ (t : NNReal) (f g : D) (S : ℕ → Finset IE) (A : ℕ → Cfg), (∀ U : Finset IE, ∀ᶠ n in atTop, U ⊆ S n) →
        Tendsto (fun n => Pair beta t (S n) (A n) f.val g.val) atTop (𝓝 ⟪I2[μ] g.val,T t (I2[μ] f.val)⟫_ℝ)) ∧
      (∀ t, T t (I2[μ] 1) = I2[μ] 1) ∧ (∀ t, (T t).adjoint = T t) ∧
      (∀ (t : NNReal) (x : Hil[μ]), NN μ x → NN μ (T t x)) ∧ (∀ (t : NNReal) (x : Hil[μ]), (∫ X, T t x X ∂μ) = ∫ X, x X ∂μ) ∧
      (∀ (t : NNReal) (x : Hil[μ]), (∫ X, x X ∂μ) = 0 → (∫ X, T t x X ∂μ) = 0) ∧ (∀ f g : Obs, Continuous (fun t => ⟪I2[μ] g,T t (I2[μ] f)⟫_ℝ - (∫ X, f X ∂μ) * (∫ X, g X ∂μ))) ∧
      (∀ (t : NNReal) (x : Hil[μ]), (∫ X, x X ∂μ) = 0 → ‖T t x‖ ≤ Real.exp (-(1-72*|beta|)*(t : ℝ)) * ‖x‖ ∧
        ‖T t x‖ ≤ Real.exp (-95*(t : ℝ)/96) * ‖x‖ ∧ (1-Real.exp (-(1-72*|beta|)*(t : ℝ)))*‖x‖^2 ≤ ⟪x,x-T t x⟫_ℝ) ∧
      (∀ (J F : Finset IE) (f g : D), Local J f.val → Local F g.val → ∀ a b : ℝ, 0 < a → 0 ≤ b → (∀ U, |f.val U| ≤ a) → (∀ U, |g.val U| ≤ b) →
        ∀ (t : NNReal) (k : ℕ), 0 < k → Disjoint (Ball F (k-1)) J → Cost μ f.val a ≤ Real.log 2 ∧
        |⟪I2[μ] g.val,T t (I2[μ] f.val)⟫_ℝ - (∫ X, f.val X ∂μ) * (∫ X, g.val X ∂μ)| ≤ min (‖I2[μ] g.val‖ * (Real.exp (-(1-72*|beta|)*(t : ℝ)) * ‖I2[μ] f.val‖))
            (Amp J F a b (Cost μ f.val a) * Real.exp (-(7/80 : ℝ)*(t : ℝ) - (7/23040 : ℝ)*(k : ℝ)))) ∧
      ∃ V : Submodule ℝ Hil[μ], Dense (V : Set Hil[μ]) ∧
        (∀ x, x ∈ V ↔ BddAbove (Set.range fun n : ℕ => Q(T,x,n))) ∧
        (∀ x ∈ V, 0 ≤ En(T,x) ∧ Tendsto (fun n : ℕ => Q(T,x,n)) atTop (𝓝 En(T,x))) ∧ (∀ x ∈ V, ∀ a : ℝ, En(T,a • x) = a^2 * En(T,x)) ∧
        (∀ x ∈ V, ∀ y ∈ V, En(T,x+y) + En(T,x-y) = 2*En(T,x) + 2*En(T,y)) ∧
        (∀ b : ℝ, IsClosed {x : Hil[μ] | x ∈ V ∧ En(T,x) ≤ b}) ∧
        (∀ x y : Hil[μ], RG(T,x,y) → x ∈ V ∧ En(T,x) = ⟪x,-y⟫_ℝ) ∧
        (∀ x ∈ V, I2[μ] 1 - Lp.posPart (I2[μ] 1 - Lp.posPart x) ∈ V ∧ En(T,I2[μ] 1 - Lp.posPart (I2[μ] 1 - Lp.posPart x)) ≤ En(T,x)) ∧
        (∀ x ∈ V, (1-72*|beta|)*‖x - (∫ X, x X ∂μ) • I2[μ] 1‖^2 ≤ En(T,x) ∧ ‖x - (∫ X, x X ∂μ) • I2[μ] 1‖^2 ≤ (96/95)*En(T,x)) ∧
        (∀ x y : Hil[μ], (∀ᵐ X ∂μ, x X = Real.exp (y X)) →
          (∀ t : NNReal, (1-Rate(t))*Ent μ (fun X => x X) ≤ ⟪y,x - T t x⟫_ℝ) ∧
          (x ∈ V → y ∈ V → (7/20)*Ent μ (fun X => x X) ≤ (En(T,x+y) - En(T,x-y))/4)) ∧
        (∀ (x : Hil[μ]), NN μ x → ∀ t : NNReal,
          Ent μ (fun X => T t x X) ≤ Rate(t)*Ent μ (fun X => x X)) ∧
        ∃ S : NNReal → L μ →L[ℝ] L μ,
          (∀ t v, S t (Embed μ v) = Embed μ (T t v)) ∧
          (∀ t (F : L μ →L[ℝ] L μ), (∀ v, F (Embed μ v) = Embed μ (T t v)) → S t = F) ∧
          S 0 = 1 ∧ (∀ s t, S (s+t) = S s * S t) ∧
          (∀ t u, ‖S t u‖ ≤ ‖u‖) ∧ (∀ t u, (∫ U, S t u U ∂μ) = ∫ U, u U ∂μ) ∧
          (∀ t u, 0 ≤ u → 0 ≤ S t u) ∧ (∀ t, S t (Embed μ (I2[μ] 1)) = Embed μ (I2[μ] 1)) ∧
          ∀ u : L μ, 0 ≤ u → Integrable (fun X => Psi (u X)) μ → ∀ t : NNReal,
            Integrable (fun X => Psi (S t u X)) μ ∧
            Ent μ (fun X => S t u X) ≤ Rate(t)*Ent μ (fun X => u X) ∧
            ((∫ U, u U ∂μ) = 1 →
              (∫ U, |S t u U - 1| ∂μ) ≤ Real.sqrt (2*Ent μ (fun U => u U))*Real.exp (-(7/40 : ℝ)*(t : ℝ)) ∧
              ∀ (F : Finset IE) (d : ℕ) (O : Obs) (M : ℝ), 0 ≤ M → (∀ U, |O U| ≤ M) → Local F O →
                |(∫ U, S t u U * R beta (Ball F d) O U ∂μ) - (∫ U, O U ∂μ)| ≤
                  ((2*M*(F.card : ℝ)) * ((qβ beta)^d * qβ beta / (1-qβ beta))) *
                    (Real.sqrt (2*Ent μ (fun U => u U))*Real.exp (-(7/40 : ℝ)*(t : ℝ)))) := by
  obtain ⟨μ,hp,D,T,hi,hd,de,hn,hz,ha,hl,hc,ht,ho,hadj,hpos,hm,hcenter,hct,he,hbnd,
    V,hden,hV,hlim,hsm,hpar,hcl,gen,clip,poin,mlsi,dec⟩ := p4Q2PZ37BCM_decay beta hb
  letI : IsProbabilityMeasure μ := hp
  choose S agree bound mass pos uniq using fun t => p4Q2PZ37BCN_extend μ (T t) (hpos t) (hm t)
  refine ⟨μ,hp,D,T,hi,hd,de,hn,hz,ha,hl,hc,ht,ho,hadj,hpos,hm,hcenter,hct,he,hbnd,
    V,hden,hV,hlim,hsm,hpar,hcl,gen,clip,poin,mlsi,dec,S,agree,uniq,?_,?_,bound,mass,pos,?_,?_⟩
  · apply uniq
    intro v
    rw [hz,ContinuousLinearMap.one_apply,ContinuousLinearMap.one_apply]
  · intro s t
    apply uniq
    intro v
    rw [ContinuousLinearMap.mul_apply,agree,agree,ha,ContinuousLinearMap.mul_apply]
  · intro t
    rw [agree,ho]
  · intro u hu huI t
    obtain ⟨hi',hd'⟩ := p4Q2PZ37BCN_entropy μ (T t) (S t) t (hpos t) (agree t) (mass t) (pos t)
      (fun v hv => dec v hv t) u hu huI
    refine ⟨hi',hd',?_⟩
    intro h1
    have hm' := (mass t u).trans h1
    have pin := p4Q2PZ37BCN_pinsker μ u (S t u) (pos t u hu) hm' hi' t hd'
    refine ⟨pin,?_⟩
    intro F d O M hM hO loc
    have hq : qβ beta < 1 := by
      change 72 * |beta| < 1
      linarith
    have hq0 : 0 ≤ qβ beta := by
      change 0 ≤ 72 * |beta|
      positivity
    exact (p4Q2PZ37BCN_ball beta μ hi (S t u) hm' F d hq O M hM hO loc).trans
      (mul_le_mul_of_nonneg_left pin (by have := sub_pos.mpr hq; positivity))

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCN_order
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCN_contract
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCN_extend
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCN_entropy
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCN_pinsker
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCN_ball
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCN_joint
