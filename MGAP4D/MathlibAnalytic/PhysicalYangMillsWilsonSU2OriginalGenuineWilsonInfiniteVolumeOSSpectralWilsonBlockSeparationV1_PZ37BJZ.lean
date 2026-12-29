import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralPairedRotationsTemporalWilsonV1_PZ37BJY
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

local notation "G" => Matrix.specialUnitaryGroup (Fin 2) ℂ
local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2
local instance : IsProbabilityMeasure (normalizedCompactHaar G) :=
  normalizedCompactHaar_isProbabilityMeasure G
local notation "DH" => (normalizedCompactHaar G)
local notation "DP" => (Measure.prod DH DH)
local notation "chi" => p4Q2PZ35C_originalOneLinkCharacter
local notation "QY" => (fun i : Fin 3 => p4Q2PZ35B_quaternionFamily (Fin.succ i))
local notation "PY" => (fun (u : Fin 5 → G) (x : G) => ∑ k, chi (x*u k))
local notation "LY" => (fun (u v : Fin 5 → G) (b : ℝ) (p : G × G) =>
  b*(chi (Prod.fst p*Prod.snd p) + PY u (Prod.fst p) + PY v (Prod.snd p)))
local notation "FY" => (fun (q : ℝ) (f g : G → ℝ) (p : G × G) =>
  q*chi (Prod.fst p*Prod.snd p) + f (Prod.fst p) + g (Prod.snd p))
local notation "IE" => IntegerHypercubicEdge
local notation "Cfg" => (IE → G)
local notation "Site" => IntegerHypercubicVertex
local notation "Obs" => C(Cfg, ℝ)
set_option quotPrecheck false
local notation "ShiftE" => (fun (a : Site) (e : IE) =>
  ((Prod.fst e + a, Prod.snd e) : IE))
local notation "Tr" => (fun (a : Site) (U : Cfg) (e : IE) => U (ShiftE (-a) e))
local notation "Axis" => (fun (i : Fin 4) (n : ℕ) =>
  (fun j : Fin 4 => if j = i then (n : ℤ) else 0 : Site))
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
local notation "IdAxes" => (Equiv.refl (Fin 4))
local notation "TimeBit" => (fun i : Fin 4 => decide (i = 0))
local notation "Theta" => (Field IdAxes TimeBit)
local notation "PathOS(" μ "," f "," g "," n ")" =>
  (∫ U, f (Theta U) * g (Tr (-Axis 0 n) U) ∂μ)
local notation "Link" => (IE × Bool)
local notation "Walk" => List Link
local notation "Val" => (fun (U : Cfg) (s : Link) => ite (Prod.snd s = true) (U (Prod.fst s)) ((U (Prod.fst s))⁻¹))
local notation "Hol" => (fun (U : Cfg) (p : Walk) => List.prod (List.map (Val U) p))
local notation "WilsonX" => (fun (p : Walk) (U : Cfg) => chi (Hol U p))
local notation "IR" => integerHypercubicPlaquetteBoundaryEdge
local notation "Face" => (fun p : IntegerHypercubicPlaquette =>
  ([(IR p 0,true),(IR p 1,true),(IR p 2,false),(IR p 3,false)] : Walk))
local notation "SqFace" => ((0, ⟨(0,1), by decide⟩) : IntegerHypercubicPlaquette)
local notation "LoopY" => WilsonX (Face SqFace)
local notation "Spatial" => (Field (Equiv.swap (0 : Fin 4) 2) (fun _ => false))
local notation "IP" => IntegerHypercubicPlaquette
local notation "Inc" => p4Q2PZ37AYE_incident
local notation "Patch" => p4Q2PZ37AYF_patch
local notation "IW" => p4Q2PZ37AYF_weight
local notation "SK" => p4Q2PZ37AYY_singleKernel
local notation "Single" => p4Q2PZ37AYY_single
local notation "I2[" μ "]" => (ContinuousMap.toLp (2 : ℝ≥0∞) μ ℝ)
local notation "RefJ" => p4Q2PZ37AZF_refresh
local notation "SingleZ" => p4Q2PZ37AYY_single
local notation "BlockZ" => (fun p : IP => ({IR p 0,IR p 2} : Finset IE))
local notation "OutZ" => (fun (S : Finset IE) (f : Obs) =>
  ∀ U V : Cfg, (∀ e ∉ S, U e = V e) → f U = f V)
local notation "MeanZ" => (fun (b : ℝ) (S : Finset IE) (f : Obs) =>
  (ContinuousMap.mk (RefJ b S f) (p4Q2PZ37AZF_refresh_cont b S f (ContinuousMap.continuous f)) : Obs))
local notation "ShadeZ" => (fun z : Site => fun d : Fin 3 =>
  Fin.ofNat 3 (Int.toNat (z (Fin.succ d) % 3)))
local notation "FarZ" => (fun (z w : Site) => ∃ d : Fin 4, z d+2 < w d ∨ w d+2 < z d)

theorem p4Q2PZ37BJZ_color (z w : Site) (h : ShadeZ z = ShadeZ w) (ne : z ≠ w)
    (t : z 0 = w 0) : FarZ z w := by
  have ex : ∃ i : Fin 3, z i.succ ≠ w i.succ := by
    by_contra! u
    exact ne (funext fun d => Fin.cases (motive := fun j => z j = w j) t u d)
  let i := Classical.choose ex
  have dif : z i.succ ≠ w i.succ := Classical.choose_spec ex
  have a := congrArg Fin.val (congrFun h i)
  change (z i.succ % 3).toNat % 3 = (w i.succ % 3).toNat % 3 at a
  refine ⟨i.succ,?_⟩
  omega

theorem p4Q2PZ37BJZ_separate (p q : IP) (h : ShadeZ p.1 = ShadeZ q.1)
    (ne : p.1 ≠ q.1) (t : p.1 0 = q.1 0) :
    Disjoint (Inc (BlockZ p)) (Inc (BlockZ q)) := by
  obtain ⟨d,hd⟩ := p4Q2PZ37BJZ_color _ _ h ne t
  apply Finset.disjoint_left.mpr
  intro s hs ht
  have bound (r : IP) (hr : s ∈ Inc (BlockZ r)) :
      r.1 d ≤ s.1 d + 1 ∧ s.1 d ≤ r.1 d + 1 := by
    obtain ⟨e,he,j,hj⟩ := (p4Q2PZ37AYE_incident_mem _ _).mp hr
    have hh := p4Q2PZ37BJE_face s j d
    rw [hj] at hh
    simp only [Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · have := p4Q2PZ37BJE_face r 0 d
      omega
    · have := p4Q2PZ37BJE_face r 2 d
      omega
  have a := bound p hs
  have b := bound q ht
  omega

theorem p4Q2PZ37BJZ_factor (S T : Finset IE) (dis : Disjoint (Inc S) (Inc T))
    (b : ℝ) (U : Cfg) : IW b (S ∪ T) U = IW b S U * IW b T U := by
  have union : Inc (S ∪ T) = Inc S ∪ Inc T := by
    ext p
    simp only [p4Q2PZ37AYE_incident_mem,Finset.mem_union]
    grind
  unfold p4Q2PZ37AYF_weight p4Q2PZ37AYE_action
  rw [union,Finset.sum_union dis,← Real.exp_add]
  congr 1
  ring

theorem p4Q2PZ37BJZ_local (S T : Finset IE) (dis : Disjoint (Inc S) (Inc T))
    (b : ℝ) (U V : Cfg) (same : ∀ e ∉ T, U e = V e) :
    IW b S U = IW b S V := by
  unfold p4Q2PZ37AYF_weight p4Q2PZ37AYE_action
  congr 2
  apply Finset.sum_congr rfl
  intro s hs
  have h (j : Fin 4) : U (IR s j) = V (IR s j) :=
    same _ (fun ht => Finset.disjoint_left.mp dis hs
      ((p4Q2PZ37AYE_incident_mem _ _).mpr ⟨_,ht,j,rfl⟩))
  simp only [p4Q2PZ37AYE_holonomy,h]

theorem p4Q2PZ37BJZ_mean (S T : Finset IE) (b : ℝ) (f : Obs) (U V : Cfg)
    (same : ∀ e ∉ T, U e = V e)
    (keep : T = S ∨ (Disjoint (Inc S) (Inc T) ∧ OutZ T f)) :
    MeanZ b S f U = MeanZ b S f V := by
  have eq (x : ↥S → G) : IW b S (Patch S U x) = IW b S (Patch S V x) ∧
      f (Patch S U x) = f (Patch S V x) := by
    rcases keep with h | ⟨dis,out⟩
    · subst T
      have e : Patch S U x = Patch S V x := by
        funext l
        by_cases hl : l ∈ S
        · simp [p4Q2PZ37AYF_patch,hl]
        · simp [p4Q2PZ37AYF_patch,hl,same l hl]
      rw [e]
      exact ⟨rfl,rfl⟩
    · have e : ∀ l ∉ T, Patch S U x l = Patch S V x l := by
        intro l hl
        by_cases m : l ∈ S <;> simp [p4Q2PZ37AYF_patch,m,same l hl]
      exact ⟨p4Q2PZ37BJZ_local S T dis b _ _ e,out _ _ e⟩
  change (∫ W, f W ∂SingleZ b S U) = ∫ W, f W ∂SingleZ b S V
  rw [p4Q2PZ37AYY_single_expectation b S U _ f.continuous,
      p4Q2PZ37AYY_single_expectation b S V _ f.continuous]
  unfold p4Q2PZ37AYF_conditional p4Q2PZ37AYF_average
  simp only [fun x => (eq x).1,fun x => (eq x).2]

theorem p4Q2PZ37BJZ_orth (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (S : Finset IE) (hi : SK b S ∘ₘ μ = μ) (f g : Obs) (out : OutZ S g) :
    ⟪I2[μ] g,I2[μ] (f - MeanZ b S f)⟫_ℝ = 0 := by
  rw [map_sub,inner_sub_right,sub_eq_zero]
  exact p4Q2PZ37BJA_pair b μ S hi _ g g.continuous.measurable
    (ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) (μ := μ) (𝕜 := ℝ) g) out f

theorem p4Q2PZ37BJZ_bessel {ι E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (I : Finset ι) (F : E) (X : ι → E)
    (diag : ∀ i ∈ I, ⟪F-X i,X i⟫_ℝ = 0)
    (off : ∀ i ∈ I, ∀ j ∈ I, j ≠ i → ⟪X j,X i⟫_ℝ = 0) :
    (∑ i ∈ I, ‖X i‖^2) ≤ ‖F‖^2 := by
  have a : ⟪F,∑ i ∈ I, X i⟫_ℝ = ∑ i ∈ I, ‖X i‖^2 := by
    rw [inner_sum]
    apply Finset.sum_congr rfl
    intro i hi
    simpa only [inner_sub_left,real_inner_self_eq_norm_sq,sub_eq_zero] using diag i hi
  have b : ‖∑ i ∈ I, X i‖^2 = ∑ i ∈ I, ‖X i‖^2 := by
    rw [← real_inner_self_eq_norm_sq,inner_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [sum_inner,Finset.sum_eq_single_of_mem i hi (off i hi),real_inner_self_eq_norm_sq]
  have h := sq_nonneg ‖F - ∑ i ∈ I, X i‖
  rw [norm_sub_sq_real,a,b] at h
  linarith

theorem p4Q2PZ37BJZ_cost (b q : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (S : Finset IE) (hi : SK b S ∘ₘ μ = μ) (R : Obs)
    (chart : ∀ U : Cfg, ∃ (u v : Fin 5 → G) (f g : G → ℝ), Continuous f ∧ Continuous g ∧
      0 < (∫ p, Real.exp (LY u v b p) ∂DP) ∧
      RefJ b S (R*R) U * (∫ p, Real.exp (LY u v b p) ∂DP) =
        ∫ p, (FY q f g p)^2 * Real.exp (LY u v b p) ∂DP) :
    q^2 ≤ 18*(1+864*|b|)^2*‖I2[μ] R‖^2 := by
  have low (U : Cfg) : q^2 ≤ 18*(1+864*|b|)^2 * RefJ b S (R*R) U := by
    obtain ⟨u,v,f,g,cf,cg,hz,h⟩ := chart U
    apply le_of_mul_le_mul_right _ hz
    rw [mul_assoc,h]
    exact p4Q2PZ37BJY_local u v b q f g cf cg
  have m := p4Q2PZ37BJA_refresh b μ S hi (fun _ => 1) measurable_const
    (integrable_const _) (fun _ _ _ => rfl) (R*R)
  simp only [one_mul,ContinuousMap.mul_apply] at m
  rw [← real_inner_self_eq_norm_sq,p4Q2PZ37BJR_inner,m,← integral_const_mul]
  have it := (p4Q2PZ37AZF_refresh_cont b S (R*R) (R*R).continuous).integrable_of_hasCompactSupport
    (μ := μ) (HasCompactSupport.of_compactSpace _)
  simpa using integral_mono (integrable_const (q^2)) (it.const_mul (18*(1+864*|b|)^2)) low

theorem p4Q2PZ37BJZ_loss (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (I : Finset Site) (p : Site → IP) (base : ∀ z ∈ I, (p z).1 = z)
    (time : ∀ z ∈ I, ∀ w ∈ I, z 0 = w 0)
    (F : Obs) (H : Site → Obs) (q : Site → ℝ)
    (hi : ∀ z ∈ I, SK b (BlockZ (p z)) ∘ₘ μ = μ)
    (rem : ∀ z ∈ I, OutZ (BlockZ (p z)) (F - H z))
    (near : ∀ z ∈ I, ∀ w ∈ I, Disjoint (Inc (BlockZ (p z))) (Inc (BlockZ (p w))) →
      OutZ (BlockZ (p w)) (H z))
    (pair : ∀ z ∈ I, (q z)^2 ≤ 18*(1+864*|b|)^2*‖I2[μ] (H z - MeanZ b (BlockZ (p z)) (H z))‖^2)
    (G0 H0 : ℝ) (diff : ‖I2[μ] F‖^2 ≤ 2*(G0-H0)) :
    (∑ z ∈ I, (q z)^2) ≤ 972*(1+864*|b|)^2*(G0-H0) := by
  let code := Fintype.equivFinOfCardEq (show Fintype.card (Fin 3 → Fin 3) = 27 by simp)
  let R : Site → Obs := fun z => H z - MeanZ b (BlockZ (p z)) (H z)
  apply p4Q2PZ37BJY_colors I (fun z => code (ShadeZ z)) q b G0 H0 (fun z => ‖I2[μ] (R z)‖^2) pair
  intro c
  rw [← Finset.sum_filter]
  refine le_trans (p4Q2PZ37BJZ_bessel _ (I2[μ] F) (fun z => I2[μ] (R z)) ?_ ?_) diff
  · intro z hz
    obtain ⟨iz,_⟩ := Finset.mem_filter.mp hz
    rw [← map_sub]
    apply p4Q2PZ37BJZ_orth b μ _ (hi z iz) (H z) (F - R z)
    intro U V e
    have m := p4Q2PZ37BJZ_mean (BlockZ (p z)) (BlockZ (p z)) b (H z) U V e (Or.inl rfl)
    have n := rem z iz U V e
    simp only [R,ContinuousMap.sub_apply] at n ⊢
    linarith only [n,m]
  · intro z hz w hw ne
    obtain ⟨iz,cz⟩ := Finset.mem_filter.mp hz
    obtain ⟨iw,cw⟩ := Finset.mem_filter.mp hw
    have eq : ShadeZ w = ShadeZ z := code.injective (cw.trans cz.symm)
    have d : Disjoint (Inc (BlockZ (p w))) (Inc (BlockZ (p z))) := by
      apply p4Q2PZ37BJZ_separate <;> rw [base w iw,base z iz]
      · exact eq
      · exact ne
      · exact time w iw z iz
    apply p4Q2PZ37BJZ_orth b μ _ (hi z iz) (H z) (R w)
    intro U V e
    have l := near w iw z iz d
    exact congrArg₂ (fun x y : ℝ => x-y) (l _ _ e)
      (p4Q2PZ37BJZ_mean (BlockZ (p w)) (BlockZ (p z)) b (H w) U V e (Or.inr ⟨d,l⟩))

theorem p4Q2PZ37BJZ_window {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (μ : Measure Cfg) (D : Submodule ℝ Obs) (j : D →ₗ[ℝ] H) (A : H →L[ℝ] H)
    (a : D) (one : a.val = 1)
    (mat : ∀ (f g : D) (n : ℕ), ⟪j f,(A^n) (j g)⟫_ℝ = PathOS(μ,f.val,g.val,n))
    (i l : Site) (p : Site → D) (shape : ∀ u ∈ ({i,l} : Set Site), ∀ U, (p u).val U = LoopY (Spatial (Tr u U)))
    (N : ℕ) (r : ℝ) :
    ⟪j (p i),r • ∑ n ∈ Finset.range N, ((A^2)^(n+n)) (j (p l))⟫_ℝ -
      r*(∑ _n ∈ Finset.range N, ⟪j a,j (p i)⟫_ℝ * ⟪j a,j (p l)⟫_ℝ) =
    r*(∑ n ∈ Finset.range N,
      ((∫ U, LoopY (Spatial (Tr i (Theta U))) * LoopY (Spatial (Tr l (Tr (-Axis 0 (2*(2*n))) U))) ∂μ) -
      (∫ U, LoopY (Spatial (Tr i U)) ∂μ) * (∫ U, LoopY (Spatial (Tr l U)) ∂μ))) := by
  rw [real_inner_smul_right,inner_sum,← mul_sub,← Finset.sum_sub_distrib]
  apply congrArg (fun x : ℝ => r*x)
  apply Finset.sum_congr rfl
  intro n _
  rw [← two_mul n,pow_mul (A^2) 2 n]
  exact p4Q2PZ37BJX_wilson μ D j A a one mat i l p shape n

local notation "PosZ" => (Fin 3 → ℤ)

theorem p4Q2PZ37BJZ_rows (s : Finset PosZ) (a A m C : ℝ)
    (ha : 0 < a) (haA : a ≤ A) (hm : 0 < m) (hc : 0 ≤ C)
    (K : PosZ → PosZ → ℝ) (sym : ∀ i j, K i j = K j i)
    (env : ∀ i ∈ s, ∀ l ∈ s, |K i l| ≤ C * Real.exp (-(m*a) *
      (((l 0 - i 0).natAbs : ℝ) + (l 1 - i 1).natAbs + (l 2 - i 2).natAbs)))
    (q : PosZ → ℝ) :
    (∑ i ∈ s, ∑ j ∈ s, q i*q j*K i j) ≤ C/a^3*(A+2/m)^3*(∑ i ∈ s, (q i)^2) := by
  let L := C/a^3*(A+2/m)^3
  have row (i : PosZ) (hi : i ∈ s) : (∑ j ∈ s, |K i j|) ≤ L := by
    apply p4Q2PZ37BGC_row s a A m ha haA hm i (fun j => |K i j|) (C/a^3) (by positivity)
    intro j hj
    rw [← mul_assoc,div_mul_cancel₀ _ (by positivity : a^3 ≠ 0)]
    exact env i hi j hj
  have bound : (∑ i ∈ s, ∑ j ∈ s, (q i)^2*|K i j|) ≤ L*(∑ i ∈ s, (q i)^2) := by
    rw [mul_comm L,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (row i hi) (sq_nonneg _)
  have second : (∑ i ∈ s, ∑ j ∈ s, (q j)^2*|K i j|) ≤ L*(∑ i ∈ s, (q i)^2) := by
    rw [Finset.sum_comm]
    convert bound using 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [sym j i]
  have step : 2*(∑ i ∈ s, ∑ j ∈ s, q i*q j*K i j) ≤
      (∑ i ∈ s, ∑ j ∈ s, (q i)^2*|K i j|) + (∑ i ∈ s, ∑ j ∈ s, (q j)^2*|K i j|) := by
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    rcases le_total 0 (K i j) with h | h
    · rw [abs_of_nonneg h]
      nlinarith only [mul_nonneg (sq_nonneg (q i-q j)) h]
    · rw [abs_of_nonpos h]
      nlinarith only [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (q i+q j)) h]
  change _ ≤ L * _
  linarith only [step,bound,second]

theorem p4Q2PZ37BJZ_dense {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U : E →L[ℝ] E) (W : Submodule ℝ E) (dense : Dense (W : Set E))
    (r : ℝ) (hr : 0 ≤ r) (low : r < ‖U‖) :
    ∃ z ∈ W, ‖z‖ = 1 ∧ r < ‖U z‖ := by
  have ex : ∃ v ∈ W, r*‖v‖ < ‖U v‖ := by
    by_contra! h
    have c : IsClosed {v : E | ‖U v‖ ≤ r*‖v‖} :=
      isClosed_le U.continuous.norm (continuous_const.mul continuous_norm)
    have inc : (W : Set E) ⊆ {v : E | ‖U v‖ ≤ r*‖v‖} := fun v hv => h v hv
    exact low.not_ge (U.opNorm_le_bound hr (fun v => closure_minimal inc c (dense v)))
  obtain ⟨v,hv,gt⟩ := ex
  have hp : 0 < ‖v‖ := norm_pos_iff.mpr (by
    intro e
    simp [e] at gt)
  refine ⟨‖v‖⁻¹ • v,W.smul_mem _ hv,?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']
  · rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_eq_div]
    exact (lt_div_iff₀ hp).mpr gt

theorem p4Q2PZ37BJZ_trial {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (U : E →L[ℝ] E) (hn : ‖U‖ ≤ 1) (W : Submodule ℝ E) (dense : Dense (W : Set E))
    (a D : ℝ) (ha : 0 < a) (hd : 0 ≤ D) (small : 0 ≤ 1-D*a) (low : 1-D*a < ‖U‖) :
    ∃ z ∈ W, ‖z‖ = 1 ∧ ‖z‖^2-‖U z‖^2 ≤ a*(2*D) ∧
      ∀ (V : Submodule ℝ E), z ∈ V → ∀ y x : E, x ∈ V →
      (∀ v ∈ V, a*⟪y,v⟫_ℝ = (1+a)*⟪x,v⟫_ℝ - ⟪U x,U v⟫_ℝ) →
      ∀ h : ℝ, 0 ≤ h → h ≤ ⟪y,z⟫_ℝ → h^2/(1+2*D) ≤ ⟪y,x⟫_ℝ := by
  obtain ⟨z,hz,unit,gt⟩ := p4Q2PZ37BJZ_dense U W dense _ small low
  have loss : ‖z‖^2-‖U z‖^2 ≤ a*(2*D) := by
    rw [unit]
    nlinarith only [sq_nonneg (D*a),pow_le_pow_left₀ small gt.le 2]
  refine ⟨z,hz,unit,loss,?_⟩
  intro V hv y x hx normal h hh hit
  exact p4Q2PZ37BJX_detect U hn a ha V y x hx normal z hv h 1 (2*D)
    (by positivity) hit hh (by rw [unit]; norm_num) loss

end
end MGAP4D.MathlibAnalytic
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJZ_color
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJZ_separate
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJZ_factor
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJZ_local
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJZ_mean
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJZ_orth
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJZ_bessel
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJZ_cost
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJZ_loss
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJZ_window
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJZ_rows
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJZ_dense
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJZ_trial
