import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineFiniteWilsonConditionalSpecificationV5_PZ37AYC
import Mathlib.Tactic

/-! Genuine local cancellation for the finite Wilson conditional specification.
The incident plaquettes are defined by the actual positive boundary
multiplicities. The exterior Wilson action cancels from the conditional
ratio. The remaining action depends only on the boundary edges of the
incident plaquettes. No infinite-lattice incidence matching is assumed. -/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory
open scoped Classical BigOperators Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000

local notation "G" => Matrix.specialUnitaryGroup (Fin 2) ℂ
local notation "Edge" => PeriodicHypercubicEdge
local notation "Plaquette" => PeriodicHypercubicPlaquette
local notation "BM" => p4Q2PZ37AWK_boundaryMultiplicity
local notation "Edges" => p4Q2PZ37AWN_edgeSupport
local notation "Hol" => periodicHypercubicPlaquetteHolonomy
local notation "En" => specialUnitaryWilsonPlaquetteEnergy 2
local notation "chi" => p4Q2PZ35C_originalOneLinkCharacter
local notation "Av" => p4Q2PZ37AYC_average
local notation "W" => p4Q2PZ37AXV_weight
local notation "K" => p4Q2PZ37AYC_conditional
local notation "Mu" => p4Q2PZ37AYA_gibbs
local notation "Depends" => p4Q2PZ37AWO_depends
local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2
variable {n : ℕ} [NeZero n]
local notation "Cfg" => (Edge n → G)

def p4Q2PZ37AYD_incident (D : Finset (Edge n)) : Finset (Plaquette n) :=
  Finset.univ.filter (fun p => ∃ e ∈ D, 0 < BM p e)
local notation "Inc" => p4Q2PZ37AYD_incident

def p4Q2PZ37AYD_exterior (D : Finset (Edge n)) : Finset (Plaquette n) :=
  Finset.univ.filter (fun p => ¬ ∃ e ∈ D, 0 < BM p e)
local notation "Ext" => p4Q2PZ37AYD_exterior

def p4Q2PZ37AYD_action (P : Finset (Plaquette n)) (U : Cfg) : ℝ :=
  ∑ p ∈ P, En (Hol U p)
local notation "Act" => p4Q2PZ37AYD_action

theorem p4Q2PZ37AYD_action_split (D : Finset (Edge n)) (U : Cfg) :
    p4Q2PZ37AWJ_action U = Act (Inc D) U + Act (Ext D) U := by
  unfold p4Q2PZ37AWJ_action p4Q2PZ37AYD_action p4Q2PZ37AYD_incident p4Q2PZ37AYD_exterior
  exact (Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun p : Plaquette n => ∃ e ∈ D, 0 < BM p e) (fun p => En (Hol U p))).symm

omit [NeZero n] in
theorem p4Q2PZ37AYD_action_cont (P : Finset (Plaquette n)) :
    Continuous (Act P) := by
  unfold p4Q2PZ37AYD_action
  apply continuous_finset_sum
  intro p hp
  have h : (fun U : Cfg => En (Hol U p)) = (fun U => 1-chi (Hol U p)) := by
    funext U
    unfold p4Q2PZ35C_originalOneLinkCharacter
    ring
  rw [h]
  exact continuous_const.sub (p4Q2PZ37AWJ_face_cont p)

theorem p4Q2PZ37AYD_action_depends (P : Finset (Plaquette n)) :
    Depends (Edges P) (Act P) := by
  intro U V h
  unfold p4Q2PZ37AYD_action
  apply Finset.sum_congr rfl
  intro p hp
  apply congrArg En
  apply p4Q2PZ37AWO_holonomy_congr
  intro e he
  exact h e (Finset.mem_filter.mpr ⟨Finset.mem_univ e, ⟨p,hp,he⟩⟩)

theorem p4Q2PZ37AYD_exterior_action (D : Finset (Edge n)) (U V : Cfg)
    (h : ∀ e, e ∉ D → U e = V e) : Act (Ext D) U = Act (Ext D) V := by
  apply p4Q2PZ37AYD_action_depends
  intro e he
  obtain ⟨p,hp,hpos⟩ := (Finset.mem_filter.mp he).2
  apply h e
  intro hd
  exact (Finset.mem_filter.mp hp).2 ⟨e,hd,hpos⟩

def p4Q2PZ37AYD_weight (beta : ℝ) (P : Finset (Plaquette n)) (U : Cfg) : ℝ :=
  Real.exp (-beta * Act P U)
local notation "Wt" => p4Q2PZ37AYD_weight

omit [NeZero n] in
theorem p4Q2PZ37AYD_weight_cont (beta : ℝ) (P : Finset (Plaquette n)) :
    Continuous (Wt beta P) :=
  Real.continuous_exp.comp (continuous_const.mul (p4Q2PZ37AYD_action_cont P))

theorem p4Q2PZ37AYD_weight_split (beta : ℝ) (D : Finset (Edge n)) (U : Cfg) :
    W beta U = Wt beta (Ext D) U * Wt beta (Inc D) U := by
  unfold p4Q2PZ37AXV_weight p4Q2PZ37AYD_weight
  rw [p4Q2PZ37AYD_action_split D U, mul_add, Real.exp_add, mul_comm]

theorem p4Q2PZ37AYD_exterior_weight (beta : ℝ) (D : Finset (Edge n)) (U V : Cfg)
    (h : ∀ e, e ∉ D → U e = V e) : Wt beta (Ext D) U = Wt beta (Ext D) V := by
  unfold p4Q2PZ37AYD_weight
  rw [p4Q2PZ37AYD_exterior_action D U V h]

theorem p4Q2PZ37AYD_average_split (beta : ℝ) (D : Finset (Edge n))
    (f : Cfg → ℝ) (A : Cfg) :
    Av D (fun U => f U*W beta U) A =
      Wt beta (Ext D) A * Av D (fun U => f U*Wt beta (Inc D) U) A := by
  have h : (fun U : Cfg => f U*W beta U) =
      (fun U => Wt beta (Ext D) U*(f U*Wt beta (Inc D) U)) := by
    funext U
    rw [p4Q2PZ37AYD_weight_split beta D U]
    ring
  rw [h]
  exact p4Q2PZ37AYC_average_mul_exterior D (Wt beta (Ext D))
    (fun U => f U*Wt beta (Inc D) U) (p4Q2PZ37AYD_exterior_weight beta D) A

theorem p4Q2PZ37AYD_normalizer_split (beta : ℝ) (D : Finset (Edge n)) (A : Cfg) :
    Av D (fun U => W beta U) A =
      Wt beta (Ext D) A * Av D (Wt beta (Inc D)) A := by
  simpa only [one_mul] using p4Q2PZ37AYD_average_split beta D (fun _ => 1) A

theorem p4Q2PZ37AYD_local_normalizer_pos (beta : ℝ) (D : Finset (Edge n)) (A : Cfg) :
    0 < Av D (Wt beta (Inc D)) A := by
  have h := p4Q2PZ37AYC_normalizer_pos beta D A
  rw [p4Q2PZ37AYD_normalizer_split beta D A] at h
  have hpos : 0 < Wt beta (Ext D) A := Real.exp_pos _
  aesop

def p4Q2PZ37AYD_conditional (beta : ℝ) (D : Finset (Edge n))
    (f : Cfg → ℝ) (A : Cfg) : ℝ :=
  Av D (fun U => f U*Wt beta (Inc D) U) A / Av D (Wt beta (Inc D)) A
local notation "KL" => p4Q2PZ37AYD_conditional

theorem p4Q2PZ37AYD_conditional_eq (beta : ℝ) (D : Finset (Edge n))
    (f : Cfg → ℝ) (A : Cfg) : K beta D f A = KL beta D f A := by
  unfold p4Q2PZ37AYC_conditional p4Q2PZ37AYD_conditional
  rw [p4Q2PZ37AYD_average_split beta D f A, p4Q2PZ37AYD_normalizer_split beta D A]
  exact mul_div_mul_left _ _ (Real.exp_pos (-beta * Act (Ext D) A)).ne'

theorem p4Q2PZ37AYD_local_identity (beta : ℝ) (D : Finset (Edge n))
    (g f : Cfg → ℝ) (hg : Continuous g) (hf : Continuous f)
    (hext : ∀ A B : Cfg, (∀ e, e ∉ D → A e = B e) → g A = g B) :
    (∫ U, g U * KL beta D f U ∂(Mu n beta)) =
      ∫ U, g U*f U ∂(Mu n beta) := by
  have h : (fun U : Cfg => g U * KL beta D f U) = (fun U => g U * K beta D f U) := by
    funext U
    rw [p4Q2PZ37AYD_conditional_eq beta D f U]
  rw [h]
  exact p4Q2PZ37AYC_conditional_identity beta D g f hg hf hext

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYD_incident
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYD_exterior
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYD_action
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYD_action_split
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYD_action_cont
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYD_action_depends
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYD_exterior_action
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYD_weight
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYD_weight_cont
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYD_weight_split
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYD_exterior_weight
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYD_average_split
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYD_normalizer_split
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYD_local_normalizer_pos
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYD_conditional
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYD_conditional_eq
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYD_local_identity
