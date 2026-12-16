import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonSignedLocalDynamicalCovarianceV5_PZ37BBP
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
local notation "L" => (fun μ : Measure Cfg => Lp ℝ (1 : ℝ≥0∞) μ)
local notation "T1" => p4Q2PZ37BAY_semigroupL1
local notation "Ent" => p4Q2PZ37AZY_entropy
local notation "Psi" => (fun x : ℝ => x * Real.log x - x + 1)
local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2
local instance bbqProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
    IsProbabilityMeasure (Single beta S A) := p4Q2PZ37AYY_single_probability beta S A
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

local notation "R" => p4Q2PZ37AZF_refresh
local notation "Local" => p4Q2PZ37AZE_local
local notation "Ball" => p4Q2PZ37AZG_ball
local notation "Nbr" => p4Q2PZ37AZC_neighbors

theorem p4Q2PZ37BBQ_reverse (e f : IE) (hf : f ∈ Nbr e) : e ∈ Nbr f := by
  change f ∈ (p4Q2PZ37AYE_support (p4Q2PZ37AYE_incident {e})).erase e at hf
  change e ∈ (p4Q2PZ37AYE_support (p4Q2PZ37AYE_incident {f})).erase f
  obtain ⟨hne,h⟩ := Finset.mem_erase.mp hf
  obtain ⟨p,hp,hf'⟩ := Finset.mem_biUnion.mp h
  obtain ⟨g,hg,j,hj⟩ := (p4Q2PZ37AYE_incident_mem {e} p).mp hp
  have hge : g = e := Finset.mem_singleton.mp hg
  obtain ⟨k,_,hk⟩ := Finset.mem_image.mp hf'
  refine Finset.mem_erase.mpr ⟨Ne.symm hne,Finset.mem_biUnion.mpr ⟨p,?_,?_⟩⟩
  · exact (p4Q2PZ37AYE_incident_mem {f} p).mpr ⟨f,Finset.mem_singleton_self _,k,hk⟩
  · exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,hj.trans hge⟩

theorem p4Q2PZ37BBQ_separate (F J : Finset IE) (d r : ℕ)
    (h : Disjoint (Ball F (d+r)) J) : Disjoint (Ball F d) (Ball J r) := by
  induction r generalizing d with
  | zero => exact h
  | succ r ih =>
    have h' := ih (d+1) (by rw [show d+1+r = d+(r+1) by omega]; exact h)
    apply Finset.disjoint_left.mpr
    intro e he hj
    change e ∈ Ball J r ∪ (Ball J r).biUnion Nbr at hj
    rcases Finset.mem_union.mp hj with hj | hj
    · exact Finset.disjoint_left.mp h' (p4Q2PZ37AZG_ball_step F d he) hj
    · obtain ⟨f,hf,hef⟩ := Finset.mem_biUnion.mp hj
      exact Finset.disjoint_left.mp h'
        (p4Q2PZ37AZG_neighbor_step F d e f he (p4Q2PZ37BBQ_reverse f e hef)) hf

theorem p4Q2PZ37BBQ_distance (beta : ℝ) (S : Finset IE)
    (hS : S.Nonempty) (hb : |beta| ≤ 1 / 6912) (A : Cfg) (t : NNReal)
    (F : Finset IE) (k : ℕ) (hk : 0 < k) (hD : Ball F ((k-1)/2) ⊆ S)
    (g : Cfg → ℝ) (hg : Continuous g) (M : ℝ) (hM : 0 ≤ M)
    (hgb : ∀ U, |g U| ≤ M) (hlg : Local F g)
    (J : Finset IE) (f : Cfg → ℝ) (hc : Continuous f) (hl : Local J f)
    (a : ℝ) (ha : 0 ≤ a) (hf : ∀ U, |f U| ≤ a)
    (v : L (Single beta S A)) (hv : f =ᵐ[Single beta S A] (fun U => v U))
    (hd : Disjoint (Ball F (k-1)) J) :
    let mu := Single beta S A
    let T := T1 beta S A t
    |(∫ U, T v U * g U ∂mu) - (∫ U, T v U ∂mu) * (∫ U, g U ∂mu)| ≤
      2*a*M*((1 + 4*(F.card : ℝ))*Real.sqrt (2*Real.log 2) + (J.card : ℝ)/9) *
        Real.exp (-(7/80 : ℝ)*(t : ℝ) -
          (7/23040 : ℝ)*(k : ℝ)) := by
  let d := (k-1)/2
  let r := k-1-d
  have hsum : d+r = k-1 := by dsimp [r,d]; omega
  have hsep := p4Q2PZ37BBQ_separate F J d r (by rw [hsum]; exact hd)
  have h := p4Q2PZ37BBP_covariance beta S hS hb A t F d hD g hg M hM hgb hlg
    J f hc hl a ha hf v hv r hsep
  have h1 : (k : ℝ) ≤ 2*((r : ℝ)+1) := by
    exact_mod_cast (show k ≤ 2*(r+1) by dsimp [r,d]; omega)
  have h2 : (k : ℝ) ≤ 2*((d : ℝ)+1) := by
    exact_mod_cast (show k ≤ 2*(d+1) by dsimp [d]; omega)
  have hmin : (k : ℝ)/2 ≤ min ((r : ℝ)+1) ((d : ℝ)+1) :=
    le_min (by linarith only [h1]) (by linarith only [h2])
  intro mu T
  refine le_trans h (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
  linarith only [hmin]

theorem p4Q2PZ37BBQ_uniform (beta : ℝ) (S : Finset IE)
    (hS : S.Nonempty) (hb : |beta| ≤ 1 / 6912) (A : Cfg) (t : NNReal)
    (F : Finset IE) (k : ℕ) (hk : 0 < k) (hD : Ball F ((k-1)/2) ⊆ S)
    (g : Cfg → ℝ) (hg : Continuous g) (M : ℝ) (hM : 0 ≤ M)
    (hgb : ∀ U, |g U| ≤ M) (hlg : Local F g)
    (J : Finset IE) (f : Cfg → ℝ) (hc : Continuous f) (hl : Local J f)
    (a : ℝ) (ha : 0 ≤ a) (hf : ∀ U, |f U| ≤ a)
    (v : L (Single beta S A)) (hv : f =ᵐ[Single beta S A] (fun U => v U))
    (jMax fMax : ℕ) (hj : J.card ≤ jMax) (hF : F.card ≤ fMax)
    (hd : Disjoint (Ball F (k-1)) J) :
    let mu := Single beta S A
    let T := T1 beta S A t
    |(∫ U, T v U * g U ∂mu) - (∫ U, T v U ∂mu) * (∫ U, g U ∂mu)| ≤
      2*a*M*((1 + 4*(fMax : ℝ))*Real.sqrt (2*Real.log 2) + (jMax : ℝ)/9) *
        Real.exp (-(7/80 : ℝ)*(t : ℝ) -
          (7/23040 : ℝ)*(k : ℝ)) := by
  intro mu T
  have h := p4Q2PZ37BBQ_distance beta S hS hb A t F k hk hD g hg M hM hgb hlg
    J f hc hl a ha hf v hv hd
  refine le_trans h (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hj' : (J.card : ℝ) ≤ (jMax : ℝ) := by exact_mod_cast hj
  have hF' : (F.card : ℝ) ≤ (fMax : ℝ) := by exact_mod_cast hF
  exact add_le_add (mul_le_mul_of_nonneg_right (by linarith only [hF'])
    (Real.sqrt_nonneg _)) (by linarith only [hj'])

theorem p4Q2PZ37BBQ_limit (beta : ℝ) (S : ℕ → Finset IE)
    (hS : ∀ᶠ n in atTop, (S n).Nonempty) (hb : |beta| ≤ 1 / 6912)
    (A : ℕ → Cfg) (t : NNReal) (F : Finset IE) (k : ℕ) (hk : 0 < k)
    (hD : ∀ᶠ n in atTop, Ball F ((k-1)/2) ⊆ S n)
    (g : Cfg → ℝ) (hg : Continuous g) (M : ℝ) (hM : 0 ≤ M)
    (hgb : ∀ U, |g U| ≤ M) (hlg : Local F g)
    (J : Finset IE) (f : Cfg → ℝ) (hc : Continuous f) (hl : Local J f)
    (a : ℝ) (ha : 0 ≤ a) (hf : ∀ U, |f U| ≤ a)
    (v : ∀ n, L (Single beta (S n) (A n)))
    (hv : ∀ n, f =ᵐ[Single beta (S n) (A n)] (fun U => v n U))
    (jMax fMax : ℕ) (hj : J.card ≤ jMax) (hF : F.card ≤ fMax)
    (hd : Disjoint (Ball F (k-1)) J) (z x y : ℝ)
    (hz : Tendsto (fun n => ∫ U, T1 beta (S n) (A n) t (v n) U * g U
      ∂Single beta (S n) (A n)) atTop (𝓝 z))
    (hx : Tendsto (fun n => ∫ U, f U ∂Single beta (S n) (A n)) atTop (𝓝 x))
    (hy : Tendsto (fun n => ∫ U, g U ∂Single beta (S n) (A n)) atTop (𝓝 y)) :
    |z - x*y| ≤
      2*a*M*((1 + 4*(fMax : ℝ))*Real.sqrt (2*Real.log 2) + (jMax : ℝ)/9) *
        Real.exp (-(7/80 : ℝ)*(t : ℝ) - (7/23040 : ℝ)*(k : ℝ)) := by
  apply le_of_tendsto (hz.sub (hx.mul hy)).abs
  filter_upwards [hS,hD] with n hn hdn
  have h := p4Q2PZ37BBQ_uniform beta (S n) hn hb (A n) t F k hk hdn g hg M hM hgb hlg
    J f hc hl a ha hf (v n) (hv n) jMax fMax hj hF hd
  dsimp only at h
  rw [p4Q2PZ37BAZ_semigroupL1_mass,← integral_congr_ae (hv n)] at h
  exact h

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBQ_reverse
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBQ_separate
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBQ_distance
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBQ_uniform
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBQ_limit
