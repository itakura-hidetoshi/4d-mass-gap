import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineVolumeUniformGibbsCovarianceTransportV5_PZ37AXX
import MGAP4D.MathlibAnalytic.PhysicalYangMillsZ2InfiniteLatticePlaquetteObservable
import Mathlib.Tactic

/-! Local SU(2) cylinder observables on the actual integer and periodic lattices.
Only group-independent integer geometry is reused from the earlier geometry files.
The finite expectation is AXV's genuine Wilson expectation. No Z2 measure is used.
Finite support no-aliasing and local boundary incidence are proved here.
Global periodic graph separation and existence of a weak limit remain separate. -/
namespace MGAP4D.MathlibAnalytic
open Filter
open scoped Classical BigOperators Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000

local notation "G" => Matrix.specialUnitaryGroup (Fin 2) ℂ
local notation "IE" => IntegerHypercubicEdge
local notation "IP" => IntegerHypercubicPlaquette
local notation "Edge" => PeriodicHypercubicEdge
local notation "Red" => integerHypercubicEdgeToPeriodic
local notation "IR" => integerHypercubicPlaquetteBoundaryEdge
local notation "PR" => integerHypercubicPlaquetteToPeriodic
local notation "Step" => periodicHypercubicBoundaryStep
local notation "Cfg" => fun n : ℕ => (Edge n → G)
local notation "InfCfg" => (IE → G)
local notation "Ex" => p4Q2PZ37AXV_expectation
local notation "Sep" => p4Q2PZ37AXT_separated
local notation "Depends" => p4Q2PZ37AWO_depends
local notation "Threshold" => p4Q2PZ37AWX_threshold
local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2

def p4Q2PZ37AXY_width (S : Finset IE) : ℕ :=
  S.sup (fun e => S.sup (fun f =>
    (Finset.univ : Finset (Fin 4)).sup (fun i => (f.1 i-e.1 i).natAbs)))
local notation "Width" => p4Q2PZ37AXY_width

theorem p4Q2PZ37AXY_width_bound (S : Finset IE)
    (e f : IE) (he : e ∈ S) (hf : f ∈ S) (i : Fin 4) :
    (f.1 i-e.1 i).natAbs ≤ Width S := by
  unfold p4Q2PZ37AXY_width
  exact (Finset.le_sup (f := fun j : Fin 4 => (f.1 j-e.1 j).natAbs)
    (Finset.mem_univ i)).trans
    ((Finset.le_sup (f := fun f' : IE =>
      (Finset.univ : Finset (Fin 4)).sup (fun j => (f'.1 j-e.1 j).natAbs)) hf).trans
      (Finset.le_sup (f := fun e' : IE => S.sup (fun f' =>
        (Finset.univ : Finset (Fin 4)).sup (fun j => (f'.1 j-e'.1 j).natAbs))) he))

theorem p4Q2PZ37AXY_small_intCast_injective (n : ℕ) (a b : ℤ)
    (h : (a : ZMod n) = (b : ZMod n)) (hsmall : (b-a).natAbs < n) : a = b := by
  by_contra hne
  have hd : (n : ℤ) ∣ b-a := (ZMod.intCast_eq_intCast_iff_dvd_sub a b n).mp h
  have hba : b-a ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have hle := Int.natAbs_le_of_dvd_ne_zero hd hba
  have hnle : n ≤ (b-a).natAbs := by simpa using hle
  exact (not_le_of_gt hsmall) hnle

theorem p4Q2PZ37AXY_reduction_injOn (n : ℕ) (S : Finset IE)
    (hn : Width S < n) : Set.InjOn (Red n) (S : Set IE) := by
  intro e he f hf h
  apply Prod.ext
  · funext i
    have hi := congrFun (congrArg Prod.fst h) i
    change (e.1 i : ZMod n) = (f.1 i : ZMod n) at hi
    exact p4Q2PZ37AXY_small_intCast_injective n _ _ hi
      ((p4Q2PZ37AXY_width_bound S e f he hf i).trans_lt hn)
  · exact congrArg (fun q : Edge n => q.2) h

theorem p4Q2PZ37AXY_eventually_injOn (S : Finset IE) :
    ∀ᶠ n : ℕ in atTop, Set.InjOn (Red n) (S : Set IE) := by
  apply eventually_atTop.2
  refine ⟨Width S+1, ?_⟩
  intro n hn
  exact p4Q2PZ37AXY_reduction_injOn n S (by omega)

theorem p4Q2PZ37AXY_image_card (n : ℕ) (S : Finset IE)
    (hn : Width S < n) : (S.image (Red n)).card = S.card :=
  Finset.card_image_of_injOn (p4Q2PZ37AXY_reduction_injOn n S hn)

theorem p4Q2PZ37AXY_image_disjoint (n : ℕ) (D E : Finset IE)
    (hDE : Disjoint D E) (hn : Width (D ∪ E) < n) :
    Disjoint (D.image (Red n)) (E.image (Red n)) := by
  apply Finset.disjoint_left.mpr
  intro q hqD hqE
  obtain ⟨e,he,heq⟩ := Finset.mem_image.mp hqD
  obtain ⟨f,hf,hfq⟩ := Finset.mem_image.mp hqE
  have hef : e = f := p4Q2PZ37AXY_reduction_injOn n (D ∪ E) hn
    (Finset.mem_union_left E he) (Finset.mem_union_right D hf) (heq.trans hfq.symm)
  exact Finset.disjoint_left.mp hDE he (hef ▸ hf)

def p4Q2PZ37AXY_boundary (p : IP) : Finset IE :=
  (Finset.univ : Finset (Fin 4)).image (IR p)
local notation "Boundary" => p4Q2PZ37AXY_boundary

theorem p4Q2PZ37AXY_boundary_mem (p : IP) (i : Fin 4) : IR p i ∈ Boundary p :=
  Finset.mem_image_of_mem _ (Finset.mem_univ i)

theorem p4Q2PZ37AXY_shared_boundary_iff (n : ℕ) (p q : IP)
    (hn : Width (Boundary p ∪ Boundary q) < n) :
    (∃ i j : Fin 4, (Step n (PR n p) i).edge = (Step n (PR n q) j).edge) ↔
      (∃ i j : Fin 4, IR p i = IR q j) := by
  constructor
  · rintro ⟨i,j,h⟩
    have hr : Red n (IR p i) = Red n (IR q j) := by
      simpa only [integerHypercubicPlaquetteBoundaryEdge_toPeriodic] using h
    exact ⟨i,j,p4Q2PZ37AXY_reduction_injOn n (Boundary p ∪ Boundary q) hn
      (Finset.mem_union_left _ (p4Q2PZ37AXY_boundary_mem p i))
      (Finset.mem_union_right _ (p4Q2PZ37AXY_boundary_mem q j)) hr⟩
  · rintro ⟨i,j,h⟩
    exact ⟨i,j,by simpa only [integerHypercubicPlaquetteBoundaryEdge_toPeriodic]
      using congrArg (Red n) h⟩

def p4Q2PZ37AXY_extend (n : ℕ) (U : Cfg n) : InfCfg :=
  fun e => U (Red n e)
local notation "Extend" => p4Q2PZ37AXY_extend

theorem p4Q2PZ37AXY_extend_continuous (n : ℕ) : Continuous (Extend n) := by
  apply continuous_pi
  intro e
  exact continuous_apply (Red n e)

theorem p4Q2PZ37AXY_extend_realizes (n : ℕ) (S : Finset IE)
    (hn : Width S < n) (U : InfCfg) :
    ∃ V : Cfg n, ∀ e ∈ S, Extend n V e = U e := by
  let V : Cfg n := fun q =>
    if h : ∃ e : IE, e ∈ S ∧ Red n e = q then U (Classical.choose h) else 1
  refine ⟨V, ?_⟩
  intro e he
  have h : ∃ f : IE, f ∈ S ∧ Red n f = Red n e := ⟨e,he,rfl⟩
  change V (Red n e) = U e
  dsimp only [V]
  rw [dif_pos h]
  exact congrArg U (p4Q2PZ37AXY_reduction_injOn n S hn
    (Classical.choose_spec h).1 he (Classical.choose_spec h).2)

def p4Q2PZ37AXY_local (S : Finset IE) (f : InfCfg → ℝ) : Prop :=
  ∀ U V : InfCfg, (∀ e ∈ S, U e = V e) → f U = f V
local notation "Local" => p4Q2PZ37AXY_local

def p4Q2PZ37AXY_pullback (n : ℕ) (f : InfCfg → ℝ) : Cfg n → ℝ :=
  fun U => f (Extend n U)
local notation "Pull" => p4Q2PZ37AXY_pullback

theorem p4Q2PZ37AXY_pullback_continuous (n : ℕ) (f : InfCfg → ℝ)
    (hf : Continuous f) : Continuous (Pull n f) :=
  hf.comp (p4Q2PZ37AXY_extend_continuous n)

theorem p4Q2PZ37AXY_pullback_depends (n : ℕ) (S : Finset IE)
    (f : InfCfg → ℝ) (hf : Local S f) : Depends (S.image (Red n)) (Pull n f) := by
  intro U V h
  apply hf
  intro e he
  exact h (Red n e) (Finset.mem_image_of_mem _ he)

theorem p4Q2PZ37AXY_pullback_bound (n : ℕ) (f : InfCfg → ℝ)
    (M : ℝ) (hf : ∀ U, |f U| ≤ M) (U : Cfg n) : |Pull n f U| ≤ M :=
  hf (Extend n U)

theorem p4Q2PZ37AXY_pullback_mul (n : ℕ) (f g : InfCfg → ℝ) :
    Pull n (fun U => f U*g U) = fun V => Pull n f V*Pull n g V := rfl

theorem p4Q2PZ37AXY_local_covariance (n : ℕ) [NeZero n]
    (beta eta alpha : ℝ) (ha : 0 < alpha) (he : 0 < eta)
    (hb : |beta| ≤ Threshold (alpha+eta) alpha)
    (D E : Finset IE) (hDE : Disjoint D E) (hn : Width (D ∪ E) < n)
    (d : ℕ) (hsep : Sep (D.image (Red n)) (E.image (Red n)) d)
    (f g : InfCfg → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hfd : Local D f) (hge : Local E g)
    (M N : ℝ) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hfB : ∀ U, |f U| ≤ M) (hgB : ∀ U, |g U| ≤ N) :
    |Ex beta (Pull n (fun U => f U*g U))-Ex beta (Pull n f)*Ex beta (Pull n g)| ≤
      M*N*(24*(D.card : ℝ)*(alpha/21))*Real.exp (24*(D.card : ℝ)*(alpha/21))*
        Real.exp (-eta*(d : ℝ)) := by
  rw [p4Q2PZ37AXY_pullback_mul]
  exact p4Q2PZ37AXX_uniform_covariance beta eta alpha ha he hb
    (D.image (Red n)) (E.image (Red n)) (p4Q2PZ37AXY_image_disjoint n D E hDE hn)
    d D.card hsep Finset.card_image_le (Pull n f) (Pull n g)
    (p4Q2PZ37AXY_pullback_continuous n f hf) (p4Q2PZ37AXY_pullback_continuous n g hg)
    (p4Q2PZ37AXY_pullback_depends n D f hfd) (p4Q2PZ37AXY_pullback_depends n E g hge)
    M N hM hN (p4Q2PZ37AXY_pullback_bound n f M hfB) (p4Q2PZ37AXY_pullback_bound n g N hgB)

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXY_width
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXY_width_bound
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXY_small_intCast_injective
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXY_reduction_injOn
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXY_eventually_injOn
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXY_image_card
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXY_image_disjoint
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXY_boundary
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXY_boundary_mem
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXY_shared_boundary_iff
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXY_extend
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXY_extend_continuous
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXY_extend_realizes
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXY_local
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXY_pullback
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXY_pullback_continuous
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXY_pullback_depends
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXY_pullback_bound
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXY_pullback_mul
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXY_local_covariance
