import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineSignedIncidenceNetworkV5_PZ37AWG
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic

/-! Actual finite product Haar integration of the supported tensor
coefficients in AWG. Boundary links carry Dirac measures at fixed group
elements. Each internal physical link has a single Haar integration,
including when it occurs in multiple plaquette boundaries. The support
matrix is the exact AVY/AUS cut used by AWF, not a replacement of the
unprojected tensor coefficients. The remaining task of identifying the
Wilson-action expansion with these finite coefficients is separate. -/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory
open scoped Topology Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 5000

local notation "G" => Matrix.specialUnitaryGroup (Fin 2) ℂ
local notation "eta" => normalizedCompactHaar G
local notation "Leg" => p4Q2PZ37AWF_Leg
local notation "Pair" => p4Q2PZ37AWF_pair
local notation "Tree" => p4Q2PZ37AWF_tree
local notation "Deg" => p4Q2PZ37AVW_degree
local notation "Word" => p4Q2PZ37AUJ_Word
local notation "R" => p4Q2PZ37AUJ_tensor
local notation "WH" => p4Q2PZ37AWF_haarWeight
local notation "Edge" => PeriodicHypercubicEdge
local notation "Plaquette" => PeriodicHypercubicPlaquette
local notation "LocalInput" => p4Q2PZ37AWG_localInput
local notation "Network" => p4Q2PZ37AWG_network
local notation "Global" => p4Q2PZ37AWG_global

local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2
local instance : IsProbabilityMeasure eta := normalizedCompactHaar_isProbabilityMeasure G
attribute [local instance] p4Q2PZ37AVW_finite p4Q2PZ37AVW_dec
attribute [local instance] p4Q2PZ37AWC_finite p4Q2PZ37AWC_dec

private abbrev AwhMat (d : Leg) :=
  Matrix (Word (Deg (Tree d)+d.q)) (Word (Deg (Tree d)+d.q)) ℝ

/-- The support used in the exact AWF Haar weight. -/
def p4Q2PZ37AWH_support (d : Leg) : AwhMat d :=
  p4Q2PZ37AVB_kron (Deg (Tree d)) d.q
    (p4Q2PZ37AVY_cut (Tree d) d.s) (p4Q2PZ37AUS_channel d.q d.s)

local notation "Support" => p4Q2PZ37AWH_support

def p4Q2PZ37AWH_coefficient (d : Leg) (i : Pair d) (g : G) : ℝ :=
  (R (Deg (Tree d)+d.q) g * Support d) i.1 i.2

local notation "Coeff" => p4Q2PZ37AWH_coefficient

theorem p4Q2PZ37AWH_coefficient_cont (d : Leg) (i : Pair d) :
    Continuous (Coeff d i) := by
  unfold p4Q2PZ37AWH_coefficient
  simp only [Matrix.mul_apply]
  exact continuous_finset_sum _ (fun k _ =>
    (p4Q2PZ37AUJ_tensor_cont _ i.1 k).mul continuous_const)

theorem p4Q2PZ37AWH_integral_coefficient (d : Leg) (i : Pair d) :
    (∫ g : G, Coeff d i g ∂eta) = WH d i := by
  have h := p4Q2PZ37AUJ_integrate_mul_right (Deg (Tree d)+d.q)
    (R (Deg (Tree d)+d.q)) (p4Q2PZ37AUJ_tensor_cont _) (Support d)
  change p4Q2PZ37AUJ_project (Deg (Tree d)+d.q) * Support d =
    ((fun a b => ∫ g : G, (R (Deg (Tree d)+d.q) g * Support d) a b ∂eta) : AwhMat d) at h
  have hc := p4Q2PZ37AVH_input_comm (Deg (Tree d)) d.q d.s
    (p4Q2PZ37AVY_cut (Tree d) d.s) (p4Q2PZ37AVY_cut_inter (Tree d) d.s)
  unfold p4Q2PZ37AWF_haarWeight p4Q2PZ37AVH_project
  change (∫ g : G, Coeff d i g ∂eta) =
    (Support d * p4Q2PZ37AUS_channel (Deg (Tree d)+d.q) 0) i.1 i.2
  rw [p4Q2PZ37AUS_channel_zero]
  have hs : p4Q2PZ37AUJ_project (Deg (Tree d)+d.q) * Support d =
      Support d * p4Q2PZ37AUJ_project (Deg (Tree d)+d.q) := by
    simpa only [p4Q2PZ37AWH_support,p4Q2PZ37AUS_channel_zero] using hc.symm
  exact congrArg (fun M : AwhMat d => M i.1 i.2) (h.symm.trans hs)

/-- Odd tensor degree on an integrated physical link has zero supported
Haar weight. Boundary coefficients themselves need not vanish. -/
theorem p4Q2PZ37AWH_odd_weight (d : Leg) (i : Pair d)
    (h : Odd (Deg (Tree d)+d.q)) : WH d i = 0 := by
  unfold p4Q2PZ37AWF_haarWeight p4Q2PZ37AVH_project
  simp only [p4Q2PZ37AUS_channel_zero,p4Q2PZ37AUJ_project_odd _ h,Matrix.mul_zero,Matrix.zero_apply]

section Mixed
variable {n : ℕ}

/-- Each physical link is independently Haar-integrated or fixed, not
one independent integration for each occurrence in a plaquette. -/
def p4Q2PZ37AWH_linkMeasure (S : Finset (Edge n))
    (A : Edge n → G) (e : Edge n) : Measure G :=
  if e ∈ S then eta else Measure.dirac (A e)

local notation "LinkMu" => p4Q2PZ37AWH_linkMeasure

theorem p4Q2PZ37AWH_link_probability (S : Finset (Edge n))
    (A : Edge n → G) (e : Edge n) : IsProbabilityMeasure (LinkMu S A e) := by
  unfold p4Q2PZ37AWH_linkMeasure
  split <;> infer_instance

attribute [local instance] p4Q2PZ37AWH_link_probability

def p4Q2PZ37AWH_measure [NeZero n] (S : Finset (Edge n))
    (A : Edge n → G) : Measure (Edge n → G) :=
  Measure.pi (LinkMu S A)

local notation "Mu" => p4Q2PZ37AWH_measure

theorem p4Q2PZ37AWH_measure_probability [NeZero n] (S : Finset (Edge n))
    (A : Edge n → G) : IsProbabilityMeasure (Mu S A) := by
  unfold p4Q2PZ37AWH_measure
  infer_instance

attribute [local instance] p4Q2PZ37AWH_measure_probability

theorem p4Q2PZ37AWH_measure_boundary_congr [NeZero n] (S : Finset (Edge n))
    (A B : Edge n → G) (h : ∀ e ∉ S, A e=B e) :
    Mu S A = Mu S B := by
  unfold p4Q2PZ37AWH_measure
  congr 1
  funext e
  by_cases he : e ∈ S
  · simp [p4Q2PZ37AWH_linkMeasure,he]
  · simp [p4Q2PZ37AWH_linkMeasure,he,h e he]

theorem p4Q2PZ37AWH_measure_univ [NeZero n] (A : Edge n → G) :
    Mu Finset.univ A = Measure.pi (fun _ : Edge n => eta) := by
  unfold p4Q2PZ37AWH_measure
  congr 1
  funext e
  simp [p4Q2PZ37AWH_linkMeasure]

def p4Q2PZ37AWH_weight (D : Edge n → Leg)
    (S : Finset (Edge n)) (A : Edge n → G) (e : Edge n) (i : Pair (D e)) : ℝ :=
  if e ∈ S then WH (D e) i else Coeff (D e) i (A e)

local notation "Weight" => p4Q2PZ37AWH_weight

theorem p4Q2PZ37AWH_link_integral (D : Edge n → Leg)
    (S : Finset (Edge n)) (A : Edge n → G) (e : Edge n) (i : Pair (D e)) :
    (∫ g : G, Coeff (D e) i g ∂LinkMu S A e) = Weight D S A e i := by
  by_cases he : e ∈ S
  · simp only [p4Q2PZ37AWH_linkMeasure,p4Q2PZ37AWH_weight,if_pos he]
    exact p4Q2PZ37AWH_integral_coefficient (D e) i
  · simp only [p4Q2PZ37AWH_linkMeasure,p4Q2PZ37AWH_weight,if_neg he]
    exact integral_dirac _ _

variable (D : Edge n → Leg)

/-- The genuine local AWG factors are unchanged; each group coordinate
enters the tensor coefficient of its original physical link. -/
def p4Q2PZ37AWH_integrand [NeZero n]
    (ps : Finset (Plaquette n))
    (W : ∀ p : Plaquette n, LocalInput (fun e => Pair (D e)) p → ℝ)
    (B : ((e : Edge n) → Pair (D e)) → ℝ) (A : Edge n → G) : ℝ :=
  ∑ x : ((e : Edge n) → Pair (D e)),
    (∏ e : Edge n, Coeff (D e) (x e) (A e))*Network ps W B x

local notation "Integrand" => p4Q2PZ37AWH_integrand

theorem p4Q2PZ37AWH_term_cont [NeZero n]
    (x : (e : Edge n) → Pair (D e)) (c : ℝ) :
    Continuous (fun A : Edge n → G =>
      (∏ e : Edge n, Coeff (D e) (x e) (A e))*c) := by
  exact (continuous_finset_prod _ (fun e _ =>
    (p4Q2PZ37AWH_coefficient_cont (D e) (x e)).comp (continuous_apply e))).mul
      continuous_const

theorem p4Q2PZ37AWH_integral_global [NeZero n]
    (S : Finset (Edge n)) (A : Edge n → G)
    (ps : Finset (Plaquette n))
    (W : ∀ p : Plaquette n, LocalInput (fun e => Pair (D e)) p → ℝ)
    (B : ((e : Edge n) → Pair (D e)) → ℝ) :
    (∫ U : Edge n → G, Integrand D ps W B U ∂Mu S A) =
      Global (Weight D S A) ps W B := by
  unfold p4Q2PZ37AWH_integrand p4Q2PZ37AWG_global
  rw [integral_finset_sum _ (fun x _ =>
    (p4Q2PZ37AWH_term_cont D x (Network ps W B x)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))]
  apply Finset.sum_congr rfl
  intro x _
  rw [integral_mul_const]
  unfold p4Q2PZ37AWH_measure
  rw [integral_fintype_prod_eq_prod]
  simp only [p4Q2PZ37AWH_link_integral]

theorem p4Q2PZ37AWH_all_haar [NeZero n]
    (ps : Finset (Plaquette n))
    (W : ∀ p : Plaquette n, LocalInput (fun e => Pair (D e)) p → ℝ)
    (B : ((e : Edge n) → Pair (D e)) → ℝ) :
    (∫ U : Edge n → G, Integrand D ps W B U
      ∂Measure.pi (fun _ : Edge n => eta)) =
      Global (fun e => WH (D e)) ps W B := by
  have h := p4Q2PZ37AWH_integral_global D Finset.univ (fun _ => (1:G)) ps W B
  rw [p4Q2PZ37AWH_measure_univ] at h
  have hw : Weight D Finset.univ (fun _ => (1:G)) = (fun e => WH (D e)) := by
    funext e i
    simp only [p4Q2PZ37AWH_weight,Finset.mem_univ,if_true]
  rw [hw] at h
  exact h

theorem p4Q2PZ37AWH_mixed_onepass [NeZero n]
    (S : Finset (Edge n)) (A : Edge n → G)
    (ps : Finset (Plaquette n))
    (W : ∀ p : Plaquette n, LocalInput (fun e => Pair (D e)) p → ℝ)
    (B : ((e : Edge n) → Pair (D e)) → ℝ)
    (l : List (Edge n)) (hn : l.Nodup) (hc : ∀ e, e ∈ l)
    (x : (e : Edge n) → Pair (D e)) :
    p4Q2PZ37AWF_eval (Weight D S A) l (Network ps W B) x =
      (∫ U : Edge n → G, Integrand D ps W B U ∂Mu S A) := by
  exact (p4Q2PZ37AWG_network_onepass _ ps W B l hn hc x).trans
    (p4Q2PZ37AWH_integral_global D S A ps W B).symm

theorem p4Q2PZ37AWH_left_haar [NeZero n]
    (ps : Finset (Plaquette n))
    (W : ∀ p : Plaquette n, LocalInput (fun e => Pair (D e)) p → ℝ)
    (B : ((e : Edge n) → Pair (D e)) → ℝ)
    (l : List (Edge n)) (hn : l.Nodup) (hc : ∀ e, e ∈ l)
    (x : (e : Edge n) → Pair (D e)) :
    p4Q2PZ37AWF_resolved (fun e => p4Q2PZ37AWF_leftWeight (D e)) l
      (Network ps W B) x =
      (∫ U : Edge n → G, Integrand D ps W B U
        ∂Measure.pi (fun _ : Edge n => eta)) := by
  exact (p4Q2PZ37AWG_left_global D ps W B l hn hc x).trans
    (p4Q2PZ37AWH_all_haar D ps W B).symm

theorem p4Q2PZ37AWH_right_haar [NeZero n]
    (ps : Finset (Plaquette n))
    (W : ∀ p : Plaquette n, LocalInput (fun e => Pair (D e)) p → ℝ)
    (B : ((e : Edge n) → Pair (D e)) → ℝ)
    (l : List (Edge n)) (hn : l.Nodup) (hc : ∀ e, e ∈ l)
    (x : (e : Edge n) → Pair (D e)) :
    p4Q2PZ37AWF_resolved (fun e => p4Q2PZ37AWF_rightWeight (D e)) l
      (Network ps W B) x =
      (∫ U : Edge n → G, Integrand D ps W B U
        ∂Measure.pi (fun _ : Edge n => eta)) := by
  exact (p4Q2PZ37AWG_right_global D ps W B l hn hc x).trans
    (p4Q2PZ37AWH_all_haar D ps W B).symm

theorem p4Q2PZ37AWH_internal_odd_zero [NeZero n]
    (S : Finset (Edge n)) (A : Edge n → G)
    (ps : Finset (Plaquette n))
    (W : ∀ p : Plaquette n, LocalInput (fun e => Pair (D e)) p → ℝ)
    (B : ((e : Edge n) → Pair (D e)) → ℝ)
    (e : Edge n) (he : e ∈ S)
    (ho : Odd (Deg (Tree (D e))+(D e).q)) :
    (∫ U : Edge n → G, Integrand D ps W B U ∂Mu S A) = 0 := by
  rw [p4Q2PZ37AWH_integral_global]
  unfold p4Q2PZ37AWG_global
  apply Finset.sum_eq_zero
  intro x _
  have hz : Weight D S A e (x e) = 0 := by
    simp only [p4Q2PZ37AWH_weight,if_pos he]
    exact p4Q2PZ37AWH_odd_weight (D e) (x e) ho
  rw [Finset.prod_eq_zero (Finset.mem_univ e) hz,zero_mul]

end Mixed
end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWH_support
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWH_coefficient
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWH_coefficient_cont
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWH_integral_coefficient
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWH_odd_weight
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWH_linkMeasure
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWH_link_probability
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWH_measure
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWH_measure_probability
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWH_measure_boundary_congr
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWH_measure_univ
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWH_weight
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWH_link_integral
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWH_integrand
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWH_term_cont
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWH_integral_global
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWH_all_haar
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWH_mixed_onepass
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWH_left_haar
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWH_right_haar
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWH_internal_odd_zero
