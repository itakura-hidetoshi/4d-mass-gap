import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonConditionalEntropyDissipationV5_PZ37AZY
import Mathlib.Tactic

/-! Actual finite-volume Wilson conditional-density mixing coefficients.
The first edge e is refreshed, the second f is varied (CMT phi_{f,e}).
Suprema use the actual fixed-exterior configurations and genuine AYT
densities, not the AZX upper envelopes as definitions. The singleton
patch parameterization and exterior congruence identify the ratio family.
AZX bounds give a uniform CMT coefficient margin at |beta| <= 1/288.
No continuous-state approximate tensorization or entropy convergence is
assumed or asserted. -/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory Filter Set
open scoped Classical BigOperators Topology ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option synthInstance.maxHeartbeats 600000
set_option maxRecDepth 6000

local notation "G" => Matrix.specialUnitaryGroup (Fin 2) ℂ
local notation "IE" => IntegerHypercubicEdge
local notation "Cfg" => (IE → G)
local notation "Patch" => p4Q2PZ37AYF_patch
local notation "Rho" => p4Q2PZ37AYT_density
local notation "Ratio" => p4Q2PZ37AZX_ratio
local notation "Eps" => p4Q2PZ37AZX_epsilon
local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2

def p4Q2PZ37AZZ_exterior (S : Finset IE) (A U : Cfg) : Prop :=
  ∀ g : IE, g ∉ S → U g = A g
local notation "Ext" => p4Q2PZ37AZZ_exterior

theorem p4Q2PZ37AZZ_patch_exterior (S : Finset IE) (A : Cfg) (x : S → G) :
    Ext S A (Patch S A x) := by
  intro g hg
  simp only [p4Q2PZ37AYF_patch,dif_neg hg]

theorem p4Q2PZ37AZZ_patch_reconstruct (S : Finset IE) (A U : Cfg)
    (hU : Ext S A U) : Patch S A (fun q : S => U q) = U := by
  funext g
  by_cases hg : g ∈ S
  · simp only [p4Q2PZ37AYF_patch,dif_pos hg]
  · simpa only [p4Q2PZ37AYF_patch,dif_neg hg] using (hU g hg).symm

theorem p4Q2PZ37AZZ_density_exterior (beta : ℝ) (D : Finset IE)
    (A U : Cfg) (hU : Ext D A U) (x : D → G) :
    Rho beta D U x = Rho beta D A x := by
  rw [← p4Q2PZ37AZZ_patch_reconstruct D A U hU]
  unfold p4Q2PZ37AYT_density
  rw [p4Q2PZ37AYY_patch_absorb,p4Q2PZ37AYY_average_patch]

theorem p4Q2PZ37AZZ_density_pos (beta : ℝ) (e : IE) (U : Cfg)
    (x : ({e} : Finset IE) → G) : 0 < Rho beta {e} U x :=
  (p4Q2PZ37AYT_delta_bounds beta {e}).1.trans_le
    (p4Q2PZ37AYT_density_lower beta {e} U x)

def p4Q2PZ37AZZ_ratioValues (beta : ℝ) (S : Finset IE) (A : Cfg) (e f : IE) :
    Set ℝ :=
  {r | ∃ (U V : Cfg) (x : ({e} : Finset IE) → G),
    Ext S A U ∧ Ext S A V ∧ (∀ g : IE, g ≠ f → U g = V g) ∧
      r = Ratio beta e U V x}
local notation "RV" => p4Q2PZ37AZZ_ratioValues

def p4Q2PZ37AZZ_deltaValues (beta : ℝ) (S : Finset IE) (A : Cfg) (e f : IE) :
    Set ℝ :=
  {r | ∃ (U V : Cfg) (x y : ({e} : Finset IE) → G),
    Ext S A U ∧ Ext S A V ∧ (∀ g : IE, g ≠ f → U g = V g) ∧
      r = |Ratio beta e U V x - Ratio beta e U V y|}
local notation "DV" => p4Q2PZ37AZZ_deltaValues

theorem p4Q2PZ37AZZ_ratioValues_patch (beta : ℝ) (S : Finset IE) (A : Cfg)
    (e f : IE) (hf : f ∈ S) (r : ℝ) :
    r ∈ RV beta S A e f ↔
      ∃ (z : S → G) (y : ({f} : Finset IE) → G) (x : ({e} : Finset IE) → G),
        r = Ratio beta e (Patch S A z) (Patch {f} (Patch S A z) y) x := by
  constructor
  · rintro ⟨U,V,x,hU,_hV,hUV,hr⟩
    have hV : Ext {f} U V := by
      intro g hg
      exact (hUV g (by simpa only [Finset.mem_singleton] using hg)).symm
    refine ⟨fun q => U q,fun q => V q,x,?_⟩
    rw [p4Q2PZ37AZZ_patch_reconstruct S A U hU,
      p4Q2PZ37AZZ_patch_reconstruct {f} U V hV]
    exact hr
  · rintro ⟨z,y,x,rfl⟩
    let U := Patch S A z
    let V := Patch {f} U y
    have hU : Ext S A U := p4Q2PZ37AZZ_patch_exterior S A z
    have hVU : Ext {f} U V := p4Q2PZ37AZZ_patch_exterior {f} U y
    have hV : Ext S A V := by
      intro g hg
      have hg' : g ≠ f := fun h => hg (h ▸ hf)
      exact (hVU g (by simpa only [Finset.mem_singleton] using hg')).trans (hU g hg)
    exact ⟨U,V,x,hU,hV,fun g hg => (hVU g
      (by simpa only [Finset.mem_singleton] using hg)).symm,rfl⟩

theorem p4Q2PZ37AZZ_ratio_one (beta : ℝ) (e : IE) (A : Cfg)
    (x : ({e} : Finset IE) → G) : Ratio beta e A A x = 1 := by
  unfold p4Q2PZ37AZX_ratio
  exact div_self (p4Q2PZ37AZZ_density_pos beta e A x).ne'

theorem p4Q2PZ37AZZ_ratioValues_one (beta : ℝ) (S : Finset IE) (A : Cfg)
    (e f : IE) : 1 ∈ RV beta S A e f :=
  ⟨A,A,fun q => A q,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,
    (p4Q2PZ37AZZ_ratio_one beta e A (fun q => A q)).symm⟩

theorem p4Q2PZ37AZZ_deltaValues_zero (beta : ℝ) (S : Finset IE) (A : Cfg)
    (e f : IE) : 0 ∈ DV beta S A e f := by
  refine ⟨A,A,fun q => A q,fun q => A q,fun _ _ => rfl,fun _ _ => rfl,
    fun _ _ => rfl,?_⟩
  simp only [sub_self,abs_zero]

theorem p4Q2PZ37AZZ_ratioValues_upper (beta : ℝ) (S : Finset IE) (A : Cfg)
    (e f : IE) (r : ℝ) (hr : r ∈ RV beta S A e f) :
    r ≤ Real.exp (Eps beta e f) := by
  obtain ⟨U,V,x,_hU,_hV,hUV,rfl⟩ := hr
  exact (p4Q2PZ37AZX_ratio_bounds beta e f U V hUV x).2

theorem p4Q2PZ37AZZ_deltaValues_upper (beta : ℝ) (S : Finset IE) (A : Cfg)
    (e f : IE) (r : ℝ) (hr : r ∈ DV beta S A e f) :
    r ≤ Real.exp (Eps beta e f)-Real.exp (-Eps beta e f) := by
  obtain ⟨U,V,x,y,_hU,_hV,hUV,rfl⟩ := hr
  exact p4Q2PZ37AZX_ratio_oscillation beta e f U V hUV x y

def p4Q2PZ37AZZ_alpha (beta : ℝ) (S : Finset IE) (A : Cfg) (e f : IE) : ℝ :=
  sSup (RV beta S A e f)
local notation "Alpha" => p4Q2PZ37AZZ_alpha

def p4Q2PZ37AZZ_delta (beta : ℝ) (S : Finset IE) (A : Cfg) (e f : IE) : ℝ :=
  sSup (DV beta S A e f)
local notation "Delta" => p4Q2PZ37AZZ_delta

theorem p4Q2PZ37AZZ_alpha_majorant (beta : ℝ) (S : Finset IE) (A : Cfg)
    (e f : IE) (r : ℝ) (hr : r ∈ RV beta S A e f) :
    r ≤ Alpha beta S A e f := by
  exact le_csSup ⟨_,fun x hx => p4Q2PZ37AZZ_ratioValues_upper beta S A e f x hx⟩ hr

theorem p4Q2PZ37AZZ_delta_majorant (beta : ℝ) (S : Finset IE) (A : Cfg)
    (e f : IE) (r : ℝ) (hr : r ∈ DV beta S A e f) :
    r ≤ Delta beta S A e f := by
  exact le_csSup ⟨_,fun x hx => p4Q2PZ37AZZ_deltaValues_upper beta S A e f x hx⟩ hr

theorem p4Q2PZ37AZZ_alpha_bounds (beta : ℝ) (S : Finset IE) (A : Cfg)
    (e f : IE) : 1 ≤ Alpha beta S A e f ∧ Alpha beta S A e f ≤ Real.exp (Eps beta e f) := by
  refine ⟨p4Q2PZ37AZZ_alpha_majorant beta S A e f 1
    (p4Q2PZ37AZZ_ratioValues_one beta S A e f),?_⟩
  exact csSup_le ⟨1,p4Q2PZ37AZZ_ratioValues_one beta S A e f⟩
    (fun x hx => p4Q2PZ37AZZ_ratioValues_upper beta S A e f x hx)

theorem p4Q2PZ37AZZ_delta_bounds (beta : ℝ) (S : Finset IE) (A : Cfg)
    (e f : IE) : 0 ≤ Delta beta S A e f ∧
      Delta beta S A e f ≤ Real.exp (Eps beta e f)-Real.exp (-Eps beta e f) := by
  refine ⟨p4Q2PZ37AZZ_delta_majorant beta S A e f 0
    (p4Q2PZ37AZZ_deltaValues_zero beta S A e f),?_⟩
  exact csSup_le ⟨0,p4Q2PZ37AZZ_deltaValues_zero beta S A e f⟩
    (fun x hx => p4Q2PZ37AZZ_deltaValues_upper beta S A e f x hx)

def p4Q2PZ37AZZ_gammaEntry (beta : ℝ) (S : Finset IE) (A : Cfg) (e f : IE) : ℝ :=
  |Alpha beta S A e f * Alpha beta S A f e - 1|
local notation "Gamma" => p4Q2PZ37AZZ_gammaEntry

def p4Q2PZ37AZZ_kappaEntry (beta : ℝ) (S : Finset IE) (A : Cfg) (e f : IE) : ℝ :=
  (Delta beta S A e f + Delta beta S A f e) *
    (Alpha beta S A e f * Alpha beta S A f e)/4
local notation "Kappa" => p4Q2PZ37AZZ_kappaEntry

theorem p4Q2PZ37AZZ_entry_bounds (beta : ℝ) (S : Finset IE) (A : Cfg)
    (e f : IE) :
    Gamma beta S A e f ≤ p4Q2PZ37AZX_gammaEntry beta e f ∧
    Kappa beta S A e f ≤ p4Q2PZ37AZX_kappaEntry beta e f := by
  have ha := p4Q2PZ37AZZ_alpha_bounds beta S A e f
  have hb := p4Q2PZ37AZZ_alpha_bounds beta S A f e
  have hd := p4Q2PZ37AZZ_delta_bounds beta S A e f
  have he := p4Q2PZ37AZZ_delta_bounds beta S A f e
  exact p4Q2PZ37AZX_entry_majorants beta e f _ _ _ _
    ha.1 hb.1 ha.2 hb.2 hd.1 he.1 hd.2 he.2

theorem p4Q2PZ37AZZ_gamma_row (beta : ℝ) (S : Finset IE) (A : Cfg) (e : IE)
    (hb : |beta| ≤ 1/288) :
    (∑ f ∈ S.erase e, Gamma beta S A e f) ≤ 3/5 :=
  (Finset.sum_le_sum (fun f _ => (p4Q2PZ37AZZ_entry_bounds beta S A e f).1)).trans
    (p4Q2PZ37AZX_gamma_row beta S e hb)

theorem p4Q2PZ37AZZ_kappa_row (beta : ℝ) (S : Finset IE) (A : Cfg) (e : IE)
    (hb : |beta| ≤ 1/288) :
    (∑ f ∈ S.erase e, Kappa beta S A e f) ≤ 1/3 :=
  (Finset.sum_le_sum (fun f _ => (p4Q2PZ37AZZ_entry_bounds beta S A e f).2)).trans
    (p4Q2PZ37AZX_kappa_row beta S e hb)

def p4Q2PZ37AZZ_gamma (beta : ℝ) (S : Finset IE) (A : Cfg) : ℝ :=
  sSup (Set.range (fun e : S => ∑ f ∈ S.erase (e : IE), Gamma beta S A e f))
local notation "GammaMax" => p4Q2PZ37AZZ_gamma

def p4Q2PZ37AZZ_kappa (beta : ℝ) (S : Finset IE) (A : Cfg) : ℝ :=
  sSup (Set.range (fun e : S => ∑ f ∈ S.erase (e : IE), Kappa beta S A e f))
local notation "KappaMax" => p4Q2PZ37AZZ_kappa

theorem p4Q2PZ37AZZ_gamma_bound (beta : ℝ) (S : Finset IE) (A : Cfg)
    (hS : S.Nonempty) (hb : |beta| ≤ 1/288) : GammaMax beta S A ≤ 3/5 := by
  obtain ⟨e,he⟩ := hS
  unfold p4Q2PZ37AZZ_gamma
  apply csSup_le
  · exact ⟨_,⟨⟨e,he⟩,rfl⟩⟩
  · rintro _ ⟨g,rfl⟩
    exact p4Q2PZ37AZZ_gamma_row beta S A g hb

theorem p4Q2PZ37AZZ_kappa_bound (beta : ℝ) (S : Finset IE) (A : Cfg)
    (hS : S.Nonempty) (hb : |beta| ≤ 1/288) : KappaMax beta S A ≤ 1/3 := by
  obtain ⟨e,he⟩ := hS
  unfold p4Q2PZ37AZZ_kappa
  apply csSup_le
  · exact ⟨_,⟨⟨e,he⟩,rfl⟩⟩
  · rintro _ ⟨g,rfl⟩
    exact p4Q2PZ37AZZ_kappa_row beta S A g hb

theorem p4Q2PZ37AZZ_margin (beta : ℝ) (S : Finset IE) (A : Cfg)
    (hS : S.Nonempty) (hb : |beta| ≤ 1/288) :
    GammaMax beta S A + KappaMax beta S A ≤ 14/15 := by
  linarith only [p4Q2PZ37AZZ_gamma_bound beta S A hS hb,
    p4Q2PZ37AZZ_kappa_bound beta S A hS hb]

theorem p4Q2PZ37AZZ_constant_bound (beta : ℝ) (S : Finset IE) (A : Cfg)
    (hS : S.Nonempty) (hb : |beta| ≤ 1/288) :
    0 < 1-GammaMax beta S A-KappaMax beta S A ∧
      1/(1-GammaMax beta S A-KappaMax beta S A) ≤ 15 := by
  have hm := p4Q2PZ37AZZ_margin beta S A hS hb
  have hp : 0 < 1-GammaMax beta S A-KappaMax beta S A := by linarith
  exact ⟨hp,(div_le_iff₀ hp).2 (by linarith)⟩

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZZ_exterior
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZZ_patch_exterior
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZZ_patch_reconstruct
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZZ_density_exterior
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZZ_density_pos
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZZ_ratioValues
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZZ_deltaValues
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZZ_ratioValues_patch
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZZ_ratio_one
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZZ_ratioValues_one
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZZ_deltaValues_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZZ_ratioValues_upper
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZZ_deltaValues_upper
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZZ_alpha
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZZ_delta
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZZ_alpha_majorant
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZZ_delta_majorant
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZZ_alpha_bounds
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZZ_delta_bounds
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZZ_gammaEntry
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZZ_kappaEntry
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZZ_entry_bounds
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZZ_gamma_row
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZZ_kappa_row
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZZ_gamma
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZZ_kappa
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZZ_gamma_bound
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZZ_kappa_bound
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZZ_margin
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZZ_constant_bound
