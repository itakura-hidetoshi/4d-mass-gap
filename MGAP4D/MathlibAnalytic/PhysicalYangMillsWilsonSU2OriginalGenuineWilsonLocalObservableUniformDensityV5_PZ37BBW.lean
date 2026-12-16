import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonPositiveLocalExpectationStateV5_PZ37BBV
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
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
local instance bbwProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
    IsProbabilityMeasure (Single beta S A) := p4Q2PZ37AYY_single_probability beta S A
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

local notation "Local" => p4Q2PZ37AZE_local
local notation "Ball" => p4Q2PZ37AZG_ball


local notation "Obs" => C(Cfg, ℝ)

theorem p4Q2PZ37BBW_edge (U V : Cfg) (h : U ≠ V) :
    ∃ (e : IE) (f : Obs), Local {e} f ∧ f U = 0 ∧ f V = 1 ∧
      ∀ W, f W ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨e,he⟩ : ∃ e, U e ≠ V e := by
    by_contra! hn
    exact h (funext hn)
  have hd : Disjoint ({U e} : Set G) {V e} := by
    rw [Set.disjoint_left]
    intro x hx hy
    exact he ((Set.mem_singleton_iff.mp hx).symm.trans (Set.mem_singleton_iff.mp hy))
  obtain ⟨g,hg,hv,hb⟩ := exists_continuous_zero_one_of_isClosed
    isClosed_singleton isClosed_singleton hd
  let f : Obs := ⟨fun W => g (W e), g.continuous.comp (continuous_apply e)⟩
  refine ⟨e,f,?_,hg (Set.mem_singleton _),hv (Set.mem_singleton _),fun W => hb (W e)⟩
  intro A B hab
  exact congrArg g (hab e (Finset.mem_singleton_self e))

theorem p4Q2PZ37BBW_separates (D : Subalgebra ℝ Obs)
    (hd : ∀ f : Obs, f ∈ D ↔ ∃ F : Finset IE, Local F f) :
    D.SeparatesPoints := by
  intro U V h
  obtain ⟨e,f,hf,hu,hv,_⟩ := p4Q2PZ37BBW_edge U V h
  refine ⟨_,⟨f,(hd f).mpr ⟨{e},hf⟩,rfl⟩,?_⟩
  change f U ≠ f V
  rw [hu,hv]
  exact zero_ne_one

theorem p4Q2PZ37BBW_closure (D : Subalgebra ℝ Obs)
    (hd : ∀ f : Obs, f ∈ D ↔ ∃ F : Finset IE, Local F f) :
    D.topologicalClosure = ⊤ := by
  exact ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints D
    (p4Q2PZ37BBW_separates D hd)

theorem p4Q2PZ37BBW_approx (D : Subalgebra ℝ Obs)
    (hd : ∀ f : Obs, f ∈ D ↔ ∃ F : Finset IE, Local F f)
    (f : Obs) (ε : ℝ) (hε : 0 < ε) :
    ∃ g : D, ‖g.val - f‖ < ε := by
  exact ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints
    D (p4Q2PZ37BBW_separates D hd) f ε hε

theorem p4Q2PZ37BBW_uniform (f : Obs) (ε : ℝ) (hε : 0 < ε) :
    ∃ (F : Finset IE) (g : Obs), Local F g ∧ ‖g - f‖ < ε ∧
      ∀ U, |g U - f U| < ε := by
  obtain ⟨D,hd⟩ := p4Q2PZ37BBV_algebra
  obtain ⟨g,hg⟩ := p4Q2PZ37BBW_approx D hd f ε hε
  obtain ⟨F,hF⟩ := (hd _).mp g.property
  refine ⟨F,g.val,hF,hg,fun U => ?_⟩
  rw [← Real.norm_eq_abs]
  exact lt_of_le_of_lt ((g.val - f).norm_coe_le_norm U) hg

theorem p4Q2PZ37BBW_dense :
    Dense {g : Obs | ∃ F : Finset IE, Local F g} := by
  intro f
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨F,g,hl,hg,_⟩ := p4Q2PZ37BBW_uniform f ε hε
  exact ⟨g,⟨F,hl⟩,by rw [dist_comm, dist_eq_norm]; exact hg⟩

theorem p4Q2PZ37BBW_unique (w v : Obs → ℝ) (hw : Continuous w) (hv : Continuous v)
    (h : ∀ (F : Finset IE) (g : Obs), Local F g → w g = v g) :
    w = v := by
  funext f
  have hs : {g : Obs | ∃ F : Finset IE, Local F g} ⊆ {g | w g = v g} := by
    rintro g ⟨F,hF⟩
    exact h F g hF
  exact closure_minimal hs (isClosed_eq hw hv) (p4Q2PZ37BBW_dense f)

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBW_edge
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBW_separates
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBW_closure
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBW_approx
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBW_uniform
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBW_dense
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBW_unique
