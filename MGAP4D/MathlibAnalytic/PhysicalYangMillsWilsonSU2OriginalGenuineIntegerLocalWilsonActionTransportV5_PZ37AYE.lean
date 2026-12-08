import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineLocalWilsonActionCancellationV5_PZ37AYD
import Mathlib.Tactic

/-! Actual integer-lattice incident plaquettes and their periodic images.
Enumerate the finite based plaquettes through their signed physical
boundary slots, not through a new interaction graph. The periodic image
is the exact AYD incident set even when small tori have aliases.
Cofinal no-aliasing permits transport of the genuine local action sum. -/
namespace MGAP4D.MathlibAnalytic
open Filter
open scoped Classical BigOperators Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000

local notation "G" => Matrix.specialUnitaryGroup (Fin 2) ℂ
local notation "IE" => IntegerHypercubicEdge
local notation "IP" => IntegerHypercubicPlaquette
local notation "Pair" => PeriodicHypercubicAxisPair
local notation "Edge" => PeriodicHypercubicEdge
local notation "Plaquette" => PeriodicHypercubicPlaquette
local notation "IR" => integerHypercubicPlaquetteBoundaryEdge
local notation "PR" => integerHypercubicPlaquetteToPeriodic
local notation "Red" => integerHypercubicEdgeToPeriodic
local notation "Step" => periodicHypercubicBoundaryStep
local notation "BM" => p4Q2PZ37AWK_boundaryMultiplicity
local notation "SA" => p4Q2PZ37AWT_slotAxis
local notation "Slots" => p4Q2PZ37AWT_slots
local notation "Boundary" => p4Q2PZ37AXY_boundary
local notation "Width" => p4Q2PZ37AXY_width
local notation "Extend" => p4Q2PZ37AXY_extend
local notation "En" => specialUnitaryWilsonPlaquetteEnergy 2
local notation "InfCfg" => (IE → G)
local notation "Act" => p4Q2PZ37AYD_action

def p4Q2PZ37AYE_decode (e : IE) (aj : Pair × Fin 4) : IP :=
  (if aj.2 = 1 then e.1 - integerHypercubicUnit aj.1.1.1
    else if aj.2 = 2 then e.1 - integerHypercubicUnit aj.1.1.2
    else e.1, aj.1)
local notation "Decode" => p4Q2PZ37AYE_decode

theorem p4Q2PZ37AYE_slot_direction (p : IP) (j : Fin 4) :
    (IR p j).2 = SA p.2 j := by
  fin_cases j <;> rfl

theorem p4Q2PZ37AYE_decode_slot (p : IP) (j : Fin 4) :
    Decode (IR p j) (p.2,j) = p := by
  apply Prod.ext
  · fin_cases j <;>
      simp [p4Q2PZ37AYE_decode, integerHypercubicPlaquetteBoundaryEdge,
        integerHypercubicShift, integerHypercubicPlaquetteFirstAxis,
        integerHypercubicPlaquetteSecondAxis]
  · rfl

theorem p4Q2PZ37AYE_boundary_decode (e : IE) (a : Pair) (j : Fin 4)
    (h : SA a j = e.2) : IR (Decode e (a,j)) j = e := by
  apply Prod.ext
  · fin_cases j <;>
      simp [p4Q2PZ37AYE_decode, integerHypercubicPlaquetteBoundaryEdge,
        integerHypercubicShift, integerHypercubicPlaquetteFirstAxis,
        integerHypercubicPlaquetteSecondAxis]
  · rw [p4Q2PZ37AYE_slot_direction]
    exact h

theorem p4Q2PZ37AYE_decode_reduce (n : ℕ) (e : IE) (a : Pair) (j : Fin 4) :
    PR n (Decode e (a,j)) = p4Q2PZ37AWT_decode (Red n e) (a,j) := by
  apply Prod.ext
  · funext i
    fin_cases j <;>
      simp [p4Q2PZ37AYE_decode, p4Q2PZ37AWT_decode,
        integerHypercubicPlaquetteToPeriodic, integerHypercubicEdgeToPeriodic,
        integerHypercubicVertexToPeriodic, integerHypercubicUnit,
        periodicHypercubicUnit, Pi.sub_apply, Int.cast_sub]
  · rfl

def p4Q2PZ37AYE_incident (D : Finset IE) : Finset IP :=
  D.biUnion (fun e => (Slots e.2).image (Decode e))
local notation "Inc" => p4Q2PZ37AYE_incident

theorem p4Q2PZ37AYE_incident_mem (D : Finset IE) (p : IP) :
    p ∈ Inc D ↔ ∃ e ∈ D, ∃ j : Fin 4, IR p j = e := by
  constructor
  · intro hp
    obtain ⟨e,he,hp⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨⟨a,j⟩,ha,rfl⟩ := Finset.mem_image.mp hp
    have hs : SA a j = e.2 := (Finset.mem_filter.mp ha).2
    exact ⟨e,he,j,p4Q2PZ37AYE_boundary_decode e a j hs⟩
  · rintro ⟨e,he,j,hj⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨e,he,Finset.mem_image.mpr ⟨(p.2,j),?_,?_⟩⟩
    · apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _,(p4Q2PZ37AYE_slot_direction p j).symm.trans
        (congrArg (fun q : IE => q.2) hj)⟩
    · rw [← hj]
      exact p4Q2PZ37AYE_decode_slot p j

theorem p4Q2PZ37AYE_incident_reduce (n : ℕ) [NeZero n] (D : Finset IE) :
    (Inc D).image (PR n) = p4Q2PZ37AYD_incident (D.image (Red n)) := by
  ext p
  constructor
  · intro hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨e,he,j,hj⟩ := (p4Q2PZ37AYE_incident_mem D q).mp hq
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,Red n e,Finset.mem_image_of_mem _ he,?_⟩
    have hb : (Step n (PR n q) j).edge = Red n e := by
      rw [← integerHypercubicPlaquetteBoundaryEdge_toPeriodic, hj]
    simpa only [hb] using p4Q2PZ37AWO_slot_positive (PR n q) j
  · intro hp
    obtain ⟨e,he,hbm⟩ := (Finset.mem_filter.mp hp).2
    obtain ⟨e0,he0,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨j,hj⟩ := p4Q2PZ37AWT_positive_slot p (Red n e0) hbm
    have hs : SA p.2 j = e0.2 :=
      (p4Q2PZ37AWT_slot_direction p j).symm.trans
        (congrArg (fun q : Edge n => q.2) hj)
    refine Finset.mem_image.mpr ⟨Decode e0 (p.2,j),?_,?_⟩
    · exact (p4Q2PZ37AYE_incident_mem D _).mpr
        ⟨e0,he0,j,p4Q2PZ37AYE_boundary_decode e0 p.2 j hs⟩
    · rw [p4Q2PZ37AYE_decode_reduce, ← hj]
      exact p4Q2PZ37AWT_decode_slot p j

def p4Q2PZ37AYE_support (P : Finset IP) : Finset IE :=
  P.biUnion Boundary
local notation "Supp" => p4Q2PZ37AYE_support

theorem p4Q2PZ37AYE_plaquette_injOn (n : ℕ) (P : Finset IP)
    (hn : Width (Supp P) < n) : Set.InjOn (PR n) (P : Set IP) := by
  intro p hp q hq h
  have hpair : p.2 = q.2 := congrArg (fun r : Plaquette n => r.2) h
  have hedge : Red n (IR p 0) = Red n (IR q 0) := by
    simp only [integerHypercubicPlaquetteBoundaryEdge_toPeriodic,h]
  have hp0 : IR p 0 ∈ Supp P := Finset.mem_biUnion.mpr
    ⟨p,hp,p4Q2PZ37AXY_boundary_mem p 0⟩
  have hq0 : IR q 0 ∈ Supp P := Finset.mem_biUnion.mpr
    ⟨q,hq,p4Q2PZ37AXY_boundary_mem q 0⟩
  have hh := p4Q2PZ37AXY_reduction_injOn n (Supp P) hn hp0 hq0 hedge
  exact Prod.ext (congrArg (fun e : IE => e.1) hh) hpair

def p4Q2PZ37AYE_holonomy (U : InfCfg) (p : IP) : G :=
  U (IR p 0) * U (IR p 1) * (U (IR p 2))⁻¹ * (U (IR p 3))⁻¹
local notation "IH" => p4Q2PZ37AYE_holonomy

theorem p4Q2PZ37AYE_holonomy_reduce (n : ℕ) (U : Edge n → G) (p : IP) :
    IH (Extend n U) p = periodicHypercubicPlaquetteHolonomy U (PR n p) := by
  have h (j : Fin 4) : Extend n U (IR p j) = U ((Step n (PR n p) j).edge) :=
    congrArg U (integerHypercubicPlaquetteBoundaryEdge_toPeriodic n p j)
  unfold p4Q2PZ37AYE_holonomy periodicHypercubicPlaquetteHolonomy
  rw [h 0,h 1,h 2,h 3]
  rfl

def p4Q2PZ37AYE_action (P : Finset IP) (U : InfCfg) : ℝ :=
  ∑ p ∈ P, En (IH U p)
local notation "IAct" => p4Q2PZ37AYE_action

theorem p4Q2PZ37AYE_action_reduce (n : ℕ) (P : Finset IP)
    (hn : Width (Supp P) < n) (U : Edge n → G) :
    IAct P (Extend n U) = Act (P.image (PR n)) U := by
  unfold p4Q2PZ37AYE_action p4Q2PZ37AYD_action
  rw [Finset.sum_image (p4Q2PZ37AYE_plaquette_injOn n P hn)]
  exact Finset.sum_congr rfl (fun p _ => congrArg En (p4Q2PZ37AYE_holonomy_reduce n U p))

theorem p4Q2PZ37AYE_incident_action_reduce (n : ℕ) [NeZero n] (D : Finset IE)
    (hn : Width (Supp (Inc D)) < n) (U : Edge n → G) :
    IAct (Inc D) (Extend n U) = Act (p4Q2PZ37AYD_incident (D.image (Red n))) U := by
  rw [p4Q2PZ37AYE_action_reduce n (Inc D) hn U,p4Q2PZ37AYE_incident_reduce n D]

theorem p4Q2PZ37AYE_eventual_action_reduce (D : Finset IE) :
    ∀ᶠ k : ℕ in atTop, ∀ U : Edge (k+1) → G,
      IAct (Inc D) (Extend (k+1) U) =
        Act (p4Q2PZ37AYD_incident (D.image (Red (k+1)))) U := by
  apply eventually_atTop.2
  refine ⟨Width (Supp (Inc D)),?_⟩
  intro k hk U
  exact p4Q2PZ37AYE_incident_action_reduce (k+1) D (by omega) U

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYE_decode
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYE_slot_direction
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYE_decode_slot
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYE_boundary_decode
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYE_decode_reduce
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYE_incident
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYE_incident_mem
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYE_incident_reduce
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYE_support
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYE_plaquette_injOn
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYE_holonomy
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYE_holonomy_reduce
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYE_action
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYE_action_reduce
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYE_incident_action_reduce
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYE_eventual_action_reduce
