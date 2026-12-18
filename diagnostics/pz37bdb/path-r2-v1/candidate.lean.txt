import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeTranslationMixingV5_PZ37BDA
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
local instance bdbProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
    IsProbabilityMeasure (Single beta S A) := p4Q2PZ37AYY_single_probability beta S A
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

/- Signed permutations act on the stored positive links by pullback.
A reversed axis changes both the initial point and the group letter. -/
local notation "Site" => IntegerHypercubicVertex
local notation "AP" => PeriodicHypercubicAxisPair
local notation "IP" => IntegerHypercubicPlaquette
local notation "Perm4" => Equiv.Perm (Fin 4)
local notation "Bits" => (Fin 4 → Bool)
local notation "Un" => integerHypercubicUnit
local notation "IR" => integerHypercubicPlaquetteBoundaryEdge
local notation "Inc" => p4Q2PZ37AYE_incident
local notation "IH" => p4Q2PZ37AYE_holonomy
local notation "Energy" => specialUnitaryWilsonPlaquetteEnergy 2
local notation "DH" => p4Q2PZ37AYF_haar
local notation "Patch" => p4Q2PZ37AYF_patch
local notation "Av" => p4Q2PZ37AYF_average
local notation "Wt" => p4Q2PZ37AYF_weight
local notation "Haar" => normalizedCompactHaar G
local notation "Obs" => C(Cfg, ℝ)
local instance : IsProbabilityMeasure Haar := normalizedCompactHaar_isProbabilityMeasure G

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
local notation "Idx" => (fun (σ : Perm4) (b : Bits) (D : Finset IE) (e : D) =>
  (Subtype.mk (Move σ b (Subtype.val e)) (Finset.mem_image_of_mem (Move σ b) (Subtype.property e)) :
    Subtype (fun u : IE => u ∈ Area σ b D)))
local notation "BasePt" => (fun (σ : Perm4) (b : Bits) (p : IP) =>
  Position σ b (Prod.fst p) + Offset σ b (Prod.fst (Subtype.val (Prod.snd p))) +
    Offset σ b (Prod.snd (Subtype.val (Prod.snd p))))
local notation "Align" => (fun (σ : Perm4) (a r : AP) =>
  Subtype.val r = (σ (Prod.fst (Subtype.val a)),σ (Prod.snd (Subtype.val a))) ∨
  Subtype.val r = (σ (Prod.snd (Subtype.val a)),σ (Prod.fst (Subtype.val a))))

theorem p4Q2PZ37BDB_geometry (σ : Perm4) (b : Bits) :
    Continuous (Field σ b) ∧ Function.Bijective (Position σ b) ∧
    Function.Bijective (Move σ b) ∧
    ∀ (x : Site) (i : Fin 4), Position σ b (x + Un i) =
      Position σ b x + (if b i = true then -Un (σ i) else Un (σ i)) := by
  have hv : Function.Bijective (Position σ b) := by
    constructor
    · intro x y h
      funext i
      have h' := congrFun h (σ i)
      by_cases hi : b i = true <;> simpa [hi] using h'
    · intro y
      refine ⟨(fun i => if b i = true then -y (σ i) else y (σ i)),?_⟩
      funext j
      obtain ⟨i,rfl⟩ := σ.surjective j
      by_cases hi : b i = true <;> simp [hi]
  refine ⟨?_,hv,⟨?_,?_⟩,?_⟩
  · apply continuous_pi
    intro e
    have h : Continuous (fun U : Cfg => U (Move σ b e)) := continuous_apply _
    by_cases he : b e.2 = true
    · simpa only [if_pos he] using h.inv
    · simpa only [if_neg he] using h
  · rintro ⟨x,i⟩ ⟨y,j⟩ h
    have he : σ i = σ j := congrArg Prod.snd h
    obtain rfl := σ.injective he
    have hx : Position σ b x + Offset σ b i = Position σ b y + Offset σ b i :=
      congrArg Prod.fst h
    exact Prod.ext (hv.1 (add_right_cancel hx)) rfl
  · rintro ⟨y,j⟩
    obtain ⟨i,rfl⟩ := σ.surjective j
    obtain ⟨x,hx⟩ := hv.2 (y - Offset σ b i)
    exact ⟨(x,i),Prod.ext ((eq_sub_iff_add_eq).mp hx) rfl⟩
  · intro x i
    funext k
    obtain ⟨j,rfl⟩ := σ.surjective k
    by_cases h : j = i
    · subst j
      by_cases hi : b i = true <;> simp [hi,integerHypercubicUnit]
      ring
    · by_cases hi : b i = true <;> simp [hi,integerHypercubicUnit,h]

theorem p4Q2PZ37BDB_face (σ : Perm4) (b : Bits) (p : IP) (r : AP)
    (hr : Align σ p.2 r) (U : Cfg) :
    (∀ e : IE, (∃ k : Fin 4, Move σ b (IR p k) = e) ↔
      ∃ k : Fin 4, IR (BasePt σ b p,r) k = e) ∧
    Energy (IH (Field σ b U) p) = Energy (IH U (BasePt σ b p,r)) := by
  let i := p.2.1.1
  let j := p.2.1.2
  let y := BasePt σ b p
  let A : IE := (y,σ i)
  let B : IE := (y + Un (σ i),σ j)
  let Cc : IE := (y + Un (σ j),σ i)
  let D : IE := (y,σ j)
  have off (k : Fin 4) : Offset σ b k = (if b k = true then -Un (σ k) else (0 : Site)) := rfl
  have step := (p4Q2PZ37BDB_geometry σ b).2.2.2
  have h0 : Move σ b (IR p 0) = if b j = true then Cc else A := by
    change (Position σ b p.1 + Offset σ b i,σ i) = _
    by_cases hj : b j = true
    · rw [if_pos hj]
      refine Prod.ext ?_ rfl
      change Position σ b p.1 + Offset σ b i =
        Position σ b p.1 + Offset σ b i + Offset σ b j + Un (σ j)
      rw [off j,if_pos hj]
      abel
    · rw [if_neg hj]
      refine Prod.ext ?_ rfl
      change Position σ b p.1 + Offset σ b i = Position σ b p.1 + Offset σ b i + Offset σ b j
      rw [off j,if_neg hj,add_zero]
  have h1 : Move σ b (IR p 1) = if b i = true then D else B := by
    change (Position σ b (p.1 + Un i) + Offset σ b j,σ j) = _
    rw [step]
    by_cases hi : b i = true
    · rw [if_pos hi,if_pos hi]
      refine Prod.ext ?_ rfl
      change Position σ b p.1 + -Un (σ i) + Offset σ b j = Position σ b p.1 + Offset σ b i + Offset σ b j
      rw [off i,if_pos hi]
    · rw [if_neg hi,if_neg hi]
      refine Prod.ext ?_ rfl
      change Position σ b p.1 + Un (σ i) + Offset σ b j =
        Position σ b p.1 + Offset σ b i + Offset σ b j + Un (σ i)
      rw [off i,if_neg hi,add_zero,add_right_comm]
  have h2 : Move σ b (IR p 2) = if b j = true then A else Cc := by
    change (Position σ b (p.1 + Un j) + Offset σ b i,σ i) = _
    rw [step]
    by_cases hj : b j = true
    · rw [if_pos hj,if_pos hj]
      refine Prod.ext ?_ rfl
      change Position σ b p.1 + -Un (σ j) + Offset σ b i =
        Position σ b p.1 + Offset σ b i + Offset σ b j
      rw [off j,if_pos hj,add_right_comm]
    · rw [if_neg hj,if_neg hj]
      refine Prod.ext ?_ rfl
      change Position σ b p.1 + Un (σ j) + Offset σ b i =
        Position σ b p.1 + Offset σ b i + Offset σ b j + Un (σ j)
      rw [off j,if_neg hj,add_zero,add_right_comm]
  have h3 : Move σ b (IR p 3) = if b i = true then B else D := by
    change (Position σ b p.1 + Offset σ b j,σ j) = _
    by_cases hi : b i = true
    · rw [if_pos hi]
      refine Prod.ext ?_ rfl
      change Position σ b p.1 + Offset σ b j =
        Position σ b p.1 + Offset σ b i + Offset σ b j + Un (σ i)
      rw [off i,if_pos hi]
      abel
    · rw [if_neg hi]
      refine Prod.ext ?_ rfl
      change Position σ b p.1 + Offset σ b j = Position σ b p.1 + Offset σ b i + Offset σ b j
      rw [off i,if_neg hi,add_zero]
  have four (c : Fin 4 → IE) (e : IE) : (∃ k, c k = e) ↔
      c 0 = e ∨ c 1 = e ∨ c 2 = e ∨ c 3 = e := by
    constructor
    · rintro ⟨k,h⟩
      fin_cases k
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
    · rintro (h|h|h|h)
      · exact ⟨0,h⟩
      · exact ⟨1,h⟩
      · exact ⟨2,h⟩
      · exact ⟨3,h⟩
  have slots (e : IE) : (∃ k : Fin 4, Move σ b (IR p k) = e) ↔
      A = e ∨ B = e ∨ Cc = e ∨ D = e := by
    rw [four (fun k => Move σ b (IR p k)) e]
    by_cases hi : b i = true <;> by_cases hj : b j = true <;>
      simp only [h0,h1,h2,h3,hi,hj,if_true] <;> tauto
  have cyc (u v : G) : Energy (u*v) = Energy (v*u) := by
    have h := specialUnitaryWilsonPlaquetteEnergy_conjInvariant u (v*u)
    rw [← mul_assoc u v u,mul_inv_cancel_right] at h
    exact h
  have flip (a c d f : G) : Energy (f*d*c⁻¹*a⁻¹) = Energy (a*c*d⁻¹*f⁻¹) := by
    simpa only [mul_inv_rev,inv_inv,mul_assoc] using
      specialUnitaryWilsonPlaquetteEnergy_inv (a*c*d⁻¹*f⁻¹)
  have word : Energy (IH (Field σ b U) p) = Energy (U A * U B * (U Cc)⁻¹ * (U D)⁻¹) := by
    change Energy ((if b i = true then (U (Move σ b (IR p 0)))⁻¹ else U (Move σ b (IR p 0))) *
      (if b j = true then (U (Move σ b (IR p 1)))⁻¹ else U (Move σ b (IR p 1))) *
      (if b i = true then (U (Move σ b (IR p 2)))⁻¹ else U (Move σ b (IR p 2)))⁻¹ *
      (if b j = true then (U (Move σ b (IR p 3)))⁻¹ else U (Move σ b (IR p 3)))⁻¹) = _
    rw [h0,h1,h2,h3]
    by_cases hi : b i = true <;> by_cases hj : b j = true
    · simpa only [if_pos hi,if_pos hj,inv_inv,mul_assoc] using
        cyc ((U Cc)⁻¹ * (U D)⁻¹) (U A * U B)
    · refine Eq.trans ?_ (flip (U A) (U B) (U Cc) (U D))
      simpa only [if_pos hi,if_neg hj,inv_inv,mul_assoc] using
        cyc (U A)⁻¹ (U D * U Cc * (U B)⁻¹)
    · refine Eq.trans ?_ (flip (U A) (U B) (U Cc) (U D))
      simpa only [if_neg hi,if_pos hj,inv_inv,mul_assoc] using
        cyc (U Cc * (U B)⁻¹ * (U A)⁻¹) (U D)
    · simp only [if_neg hi,if_neg hj]
  rw [word]
  rcases hr with h|h
  · have hfst := congrArg Prod.fst h
    have hsnd := congrArg Prod.snd h
    have hq0 : IR (BasePt σ b p,r) 0 = A := Prod.ext rfl hfst
    have hq1 : IR (BasePt σ b p,r) 1 = B :=
      Prod.ext (congrArg (integerHypercubicShift y) hfst) hsnd
    have hq2 : IR (BasePt σ b p,r) 2 = Cc :=
      Prod.ext (congrArg (integerHypercubicShift y) hsnd) hfst
    have hq3 : IR (BasePt σ b p,r) 3 = D := Prod.ext rfl hsnd
    refine ⟨fun e => ?_,?_⟩
    · rw [slots,four,hq0,hq1,hq2,hq3]
    · unfold p4Q2PZ37AYE_holonomy
      rw [hq0,hq1,hq2,hq3]
  · have hfst := congrArg Prod.fst h
    have hsnd := congrArg Prod.snd h
    have hq0 : IR (BasePt σ b p,r) 0 = D := Prod.ext rfl hfst
    have hq1 : IR (BasePt σ b p,r) 1 = Cc :=
      Prod.ext (congrArg (integerHypercubicShift y) hfst) hsnd
    have hq2 : IR (BasePt σ b p,r) 2 = B :=
      Prod.ext (congrArg (integerHypercubicShift y) hsnd) hfst
    have hq3 : IR (BasePt σ b p,r) 3 = A := Prod.ext rfl hsnd
    refine ⟨fun e => ?_,?_⟩
    · rw [slots,four,hq0,hq1,hq2,hq3]
      tauto
    · unfold p4Q2PZ37AYE_holonomy
      rw [hq0,hq1,hq2,hq3]
      exact (flip _ _ _ _).symm

theorem p4Q2PZ37BDB_action (beta : ℝ) (D : Finset IE) (σ : Perm4) (b : Bits) (U : Cfg) :
    Wt beta D (Field σ b U) = Wt beta (Area σ b D) U := by
  have axes (a : AP) : ∃ r : AP, Align σ a r := by
    have h : σ a.1.1 ≠ σ a.1.2 := σ.injective.ne (ne_of_lt a.2)
    rcases lt_or_gt_of_ne h with h|h
    · exact ⟨⟨(σ a.1.1,σ a.1.2),h⟩,Or.inl rfl⟩
    · exact ⟨⟨(σ a.1.2,σ a.1.1),h⟩,Or.inr rfl⟩
  choose ρ hρ using axes
  have inj : Function.Injective ρ := by
    intro a c h
    have ha := hρ a
    rw [h] at ha
    have hab : a.1.1 < a.1.2 := a.2
    have hcd : c.1.1 < c.1.2 := c.2
    rcases ha with ha|ha <;> rcases hρ c with hc|hc <;>
      have he := ha.symm.trans hc <;>
      have h1 := σ.injective (Prod.mk.inj he).1 <;>
      have h2 := σ.injective (Prod.mk.inj he).2
    · exact Subtype.ext (Prod.ext h1 h2)
    · rw [h1,h2] at hab
      exact False.elim ((not_lt_of_ge hcd.le) hab)
    · rw [h1,h2] at hab
      exact False.elim ((not_lt_of_ge hcd.le) hab)
    · exact Subtype.ext (Prod.ext h2 h1)
  let P : IP → IP := fun p => (BasePt σ b p,ρ p.2)
  obtain ⟨_,hv,he,_⟩ := p4Q2PZ37BDB_geometry σ b
  have hp : Function.Injective P := by
    rintro ⟨x,a⟩ ⟨y,c⟩ h
    have h' : ρ a = ρ c := congrArg Prod.snd h
    obtain rfl := inj h'
    have hx : Position σ b x + Offset σ b a.1.1 + Offset σ b a.1.2 =
        Position σ b y + Offset σ b a.1.1 + Offset σ b a.1.2 := congrArg Prod.fst h
    exact Prod.ext (hv.1 (add_right_cancel (add_right_cancel hx))) rfl
  have hs : Function.Surjective P := by
    rintro ⟨y,c⟩
    obtain ⟨a,rfl⟩ := (Finite.surjective_of_injective inj) c
    obtain ⟨x,hx⟩ := hv.2 (y - Offset σ b a.1.2 - Offset σ b a.1.1)
    exact ⟨(x,a),Prod.ext (eq_sub_iff_add_eq.mp (eq_sub_iff_add_eq.mp hx)) rfl⟩
  let face := fun (p : IP) => p4Q2PZ37BDB_face σ b p (ρ p.2) (hρ p.2) U
  have hinc : Inc (Area σ b D) = (Inc D).image P := by
    ext q
    rw [p4Q2PZ37AYE_incident_mem,Finset.mem_image]
    constructor
    · rintro ⟨v,hvD,hslt⟩
      obtain ⟨e,heD,rfl⟩ := Finset.mem_image.mp hvD
      obtain ⟨p,rfl⟩ := hs q
      obtain ⟨k,hk⟩ := ((face p).1 _).mpr hslt
      exact ⟨p,(p4Q2PZ37AYE_incident_mem D p).mpr ⟨e,heD,k,he.1 hk⟩,rfl⟩
    · rintro ⟨p,hpD,rfl⟩
      obtain ⟨e,heD,k,hk⟩ := (p4Q2PZ37AYE_incident_mem D p).mp hpD
      exact ⟨Move σ b e,Finset.mem_image_of_mem _ heD,
        ((face p).1 _).mp ⟨k,congrArg (Move σ b) hk⟩⟩
  unfold p4Q2PZ37AYF_weight
  rw [hinc]
  unfold p4Q2PZ37AYE_action
  rw [Finset.sum_image hp.injOn]
  exact congrArg (fun z : ℝ => Real.exp (-beta * z))
    (Finset.sum_congr rfl (fun p _ => (face p).2))

theorem p4Q2PZ37BDB_signedHaar (D : Finset IE) (b : D → Bool) :
    MeasurePreserving (fun x : D → G => fun e : D => if b e = true then (x e)⁻¹ else x e)
      (DH D) (DH D) := by
  let a : D → G → G := fun e u => if b e = true then u⁻¹ else u
  have ha (e : D) : MeasurePreserving (a e) Haar Haar := by
    by_cases he : b e = true
    · simpa [a,he] using normalizedCompactHaar_measurePreserving_inv G
    · simpa [a,he] using (MeasurePreserving.id Haar)
  exact MeasureTheory.measurePreserving_pi (fun _ : D => Haar) (fun _ : D => Haar) (f := a) ha

theorem p4Q2PZ37BDB_average (D : Finset IE) (σ : Perm4) (b : Bits) (A : Cfg)
    (f : Cfg → ℝ) (hf : Continuous f) :
    Av (Area σ b D) (fun U => f (Field σ b U)) A = Av D f (Field σ b A) := by
  letI := p4Q2PZ37AYF_haar_probability (Area σ b D)
  have hidx : Function.Injective (Idx σ b D) := by
    intro e u h
    exact Subtype.ext ((p4Q2PZ37BDB_geometry σ b).2.2.1.1 (congrArg Subtype.val h))
  have reindex : MeasurePreserving (fun V : ↥(Area σ b D) → G => fun e : D => V (Idx σ b D e))
      (DH (Area σ b D)) (DH D) := by
    have hind : iIndepFun (fun q : ↥(Area σ b D) => fun V : ↥(Area σ b D) → G => V q)
        (DH (Area σ b D)) := by
      unfold p4Q2PZ37AYF_haar
      exact iIndepFun_pi (μ := fun _ : ↥(Area σ b D) => Haar)
        (X := fun _ : ↥(Area σ b D) => (id : G → G)) (fun _ => measurable_id.aemeasurable)
    have hsub := iIndepFun.precomp hidx hind
    have hm (e : D) : Measurable (fun V : ↥(Area σ b D) → G => V (Idx σ b D e)) :=
      measurable_pi_apply (Idx σ b D e)
    refine ⟨measurable_pi_lambda _ hm,?_⟩
    rw [(iIndepFun_iff_map_fun_eq_pi_map (fun e : D => (hm e).aemeasurable)).mp hsub]
    unfold p4Q2PZ37AYF_haar
    congr 1
    funext e
    change (Measure.pi (fun _ : ↥(Area σ b D) => Haar)).map (Function.eval (Idx σ b D e)) = Haar
    rw [Measure.pi_map_eval]
    simp
  let act := fun V : ↥(Area σ b D) → G => fun e : D =>
    if b e.val.2 = true then (V (Idx σ b D e))⁻¹ else V (Idx σ b D e)
  have hm : MeasurePreserving act (DH (Area σ b D)) (DH D) :=
    (p4Q2PZ37BDB_signedHaar D (fun e => b e.val.2)).comp reindex
  have hp (y : ↥(Area σ b D) → G) :
      Field σ b (Patch (Area σ b D) A y) = Patch D (Field σ b A) (act y) := by
    funext e
    by_cases he : e ∈ D
    · have hv := Finset.mem_image_of_mem (Move σ b) he
      simp only [p4Q2PZ37AYF_patch,dif_pos he,dif_pos hv,act]
    · have hv : Move σ b e ∉ Area σ b D := by
        intro h
        obtain ⟨u,hu,hu'⟩ := Finset.mem_image.mp h
        exact he (((p4Q2PZ37BDB_geometry σ b).2.2.1.1 hu') ▸ hu)
      simp only [p4Q2PZ37AYF_patch,dif_neg he,dif_neg hv]
  have hc : Continuous (Patch D (Field σ b A)) := by
    have hc' : Continuous (fun x : D → G => (Field σ b A,x)) := continuous_const.prodMk continuous_id
    exact (p4Q2PZ37AYF_patch_cont D).comp hc'
  unfold p4Q2PZ37AYF_average
  rw [← hm.map_eq]
  symm
  calc
    _ = ∫ y, f (Patch D (Field σ b A) (act y)) ∂DH (Area σ b D) :=
      integral_map_of_stronglyMeasurable hm.measurable (hf.comp hc).stronglyMeasurable
    _ = _ := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun y => congrArg f (hp y).symm)

theorem p4Q2PZ37BDB_finite (beta : ℝ) (D : Finset IE) (σ : Perm4) (b : Bits) (A : Cfg) :
    MeasurePreserving (Field σ b) (Single beta (Area σ b D) A) (Single beta D (Field σ b A)) := by
  have hc := (p4Q2PZ37BDB_geometry σ b).1
  refine ⟨hc.measurable,?_⟩
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro g
  let f : Obs := g.toContinuousMap
  change (∫ U, f U ∂(Measure.map (Field σ b) (Single beta (Area σ b D) A))) =
    ∫ U, f U ∂Single beta D (Field σ b A)
  rw [integral_map_of_stronglyMeasurable hc.measurable f.continuous.stronglyMeasurable,
    p4Q2PZ37AYY_single_expectation beta (Area σ b D) A (fun U => f (Field σ b U)) (f.continuous.comp hc),
    p4Q2PZ37AYY_single_expectation beta D (Field σ b A) f f.continuous]
  have hw := p4Q2PZ37AYF_weight_cont beta D
  unfold p4Q2PZ37AYF_conditional
  rw [← p4Q2PZ37BDB_average D σ b A (fun U => f U * Wt beta D U) (f.continuous.mul hw),
    ← p4Q2PZ37BDB_average D σ b A (Wt beta D) hw]
  simp only [p4Q2PZ37BDB_action]

/-- This applies to the Gibbs witness of BDA, with no new choice of a limiting law. -/
theorem p4Q2PZ37BDB_invariant (beta : ℝ) (hb : |beta| ≤ 1/6912)
    (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, p4Q2PZ37AYY_singleKernel beta S ∘ₘ μ = μ)
    (σ : Perm4) (b : Bits) : MeasurePreserving (Field σ b) μ μ := by
  have hc := (p4Q2PZ37BDB_geometry σ b).1
  refine ⟨hc.measurable,?_⟩
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro g
  let f : Obs := g.toContinuousMap
  let u : Obs := ⟨fun U => f (Field σ b U),f.continuous.comp hc⟩
  obtain ⟨S,_,hs⟩ := p4Q2PZ37BBV_exhaust
  let A : ℕ → Cfg := fun _ => 1
  have hs' (F : Finset IE) : ∀ᶠ n in atTop, F ⊆ Area σ b (S n) := by
    let E := Equiv.ofBijective (Move σ b) (p4Q2PZ37BDB_geometry σ b).2.2.1
    filter_upwards [hs (F.image E.symm)] with n hn
    intro e he
    exact Finset.mem_image.mpr ⟨E.symm e,hn (Finset.mem_image_of_mem E.symm he),E.apply_symm_apply e⟩
  have hu := p4Q2PZ37BCE_static beta hb μ hi u (fun n => Area σ b (S n)) A hs'
  have hf := p4Q2PZ37BCE_static beta hb μ hi f S (fun n => Field σ b (A n)) hs
  change (∫ U, f U ∂(Measure.map (Field σ b) μ)) = ∫ U, f U ∂μ
  rw [integral_map_of_stronglyMeasurable hc.measurable f.continuous.stronglyMeasurable]
  refine tendsto_nhds_unique hu (hf.congr ?_)
  intro n
  change (∫ U, f U ∂Single beta (S n) (Field σ b (A n))) =
    ∫ U, f (Field σ b U) ∂Single beta (Area σ b (S n)) (A n)
  rw [← (p4Q2PZ37BDB_finite beta (S n) σ b (A n)).map_eq,
    integral_map_of_stronglyMeasurable hc.measurable f.continuous.stronglyMeasurable]

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDB_geometry
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDB_face
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDB_action
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDB_signedHaar
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDB_average
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDB_finite
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDB_invariant
