import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonRefinedRefreshEntropyV5_PZ37BAL
import Mathlib.Tactic

/-! Two-refresh entropy propagation via a fixed product reference law.
The two conditional laws are compared only at the corresponding one-edge
changes. The observable is positive and continuous, with a positive lower
bound. The coefficient does not involve the observable's upper/lower ratio.
This candidate does not assert approximate tensorization or MLSI. -/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical BigOperators Topology ENNReal ProbabilityTheory
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option synthInstance.maxHeartbeats 600000
set_option maxRecDepth 6000

local notation "G" => Matrix.specialUnitaryGroup (Fin 2) ℂ
local notation "IE" => IntegerHypercubicEdge
local notation "Cfg" => (IE → G)
local notation "Patch" => p4Q2PZ37AYF_patch
local notation "Law" => p4Q2PZ37AYT_law
local notation "Alpha" => p4Q2PZ37AZZ_alpha
local notation "Ext" => p4Q2PZ37AZZ_exterior
local notation "Phi" => p4Q2PZ37AZY_phi
local notation "BE" => p4Q2PZ37AZY_blockEntropy
local notation "R" => p4Q2PZ37AZF_refresh
local notation "Contrast" => (fun (x m : ℝ) => Phi x - Phi m - (1+Real.log m)*(x-m))
local notation "FEnt" => (fun (D : Finset IE) (mu : Measure (D → G)) (g : (D → G) → ℝ) =>
  (∫ x, Phi (g x) ∂mu) - Phi (∫ x, g x ∂mu))
local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2
local instance bamLawProbability (beta : ℝ) (D : Finset IE) (A : Cfg) :
    IsProbabilityMeasure (Law beta D A) := p4Q2PZ37AYT_law_probability beta D A

theorem p4Q2PZ37BAM_mean_cont (D E : Finset IE) (nu : Measure (E → G))
    [IsProbabilityMeasure nu] (F : (D → G) → (E → G) → ℝ)
    (hF : Continuous (fun p : (D → G) × (E → G) => F p.1 p.2)) :
    Continuous (fun t => ∫ x, F t x ∂nu) := by
  have h := continuous_parametric_integral_of_continuous (μ := nu) (f := F) hF
    (isCompact_univ : IsCompact (Set.univ : Set (E → G)))
  simpa only [setIntegral_univ] using h

theorem p4Q2PZ37BAM_mean_lower (D : Finset IE) (mu : Measure (D → G))
    [IsProbabilityMeasure mu] (g : (D → G) → ℝ) (hg : Continuous g)
    (a : ℝ) (hlo : ∀ x, a ≤ g x) : a ≤ ∫ x, g x ∂mu := by
  have hi : Integrable g mu :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc
    a = ∫ _ : D → G, a ∂mu := by simp
    _ ≤ _ := integral_mono (integrable_const a) hi hlo

theorem p4Q2PZ37BAM_entropy_average (D E : Finset IE) (mu : Measure (D → G))
    (nu : Measure (E → G)) [IsProbabilityMeasure mu] [IsProbabilityMeasure nu]
    (F : (D → G) → (E → G) → ℝ)
    (hF : Continuous (fun p : (D → G) × (E → G) => F p.1 p.2))
    (a : ℝ) (ha : 0 < a) (hlo : ∀ t x, a ≤ F t x) :
    FEnt D mu (fun t => ∫ x, F t x ∂nu) ≤
      ∫ x, FEnt D mu (fun t => F t x) ∂nu := by
  let M : (D → G) → ℝ := fun t => ∫ x, F t x ∂nu
  let N : (E → G) → ℝ := fun x => ∫ t, F t x ∂mu
  have hc1 (t : D → G) : Continuous (F t) :=
    hF.comp (continuous_const.prodMk continuous_id)
  have hc2 (x : E → G) : Continuous (fun t => F t x) :=
    hF.comp (continuous_id.prodMk continuous_const)
  have hm : Continuous M := p4Q2PZ37BAM_mean_cont D E nu F hF
  have hfs : Continuous (fun p : (E → G) × (D → G) => F p.2 p.1) :=
    hF.comp (continuous_snd.prodMk continuous_fst)
  have hn : Continuous N := p4Q2PZ37BAM_mean_cont E D mu (fun x t => F t x) hfs
  have hnlo (x : E → G) : a ≤ N x :=
    p4Q2PZ37BAM_mean_lower D mu (fun t => F t x) (hc2 x) a (fun t => hlo t x)
  have hswap : (∫ t, M t ∂mu) = ∫ x, N x ∂nu :=
    integral_integral_swap_of_hasCompactSupport (f := F) (μ := mu) (ν := nu)
      hF (HasCompactSupport.of_compactSpace _)
  let Q : (D → G) → (E → G) → ℝ := fun t x => Contrast (F t x) (N x)
  have hn' : Continuous (fun p : (D → G) × (E → G) => N p.2) :=
    hn.comp continuous_snd
  have hQ : Continuous (fun p : (D → G) × (E → G) => Q p.1 p.2) :=
    ((Real.continuous_mul_log.comp hF).sub (Real.continuous_mul_log.comp hn')).sub
      ((continuous_const.add (hn'.log (fun p => (ha.trans_le (hnlo p.2)).ne'))).mul
        (hF.sub hn'))
  have hI := p4Q2PZ37BAM_mean_cont D E nu Q hQ
  change FEnt D mu M ≤ _
  calc
    _ = ∫ t, Contrast (M t) (∫ x, N x ∂nu) ∂mu := by
      rw [← hswap, p4Q2PZ37BAH_entropy_at_mean D mu M hm]
    _ ≤ ∫ t, (∫ x, Q t x ∂nu) ∂mu := by
      apply integral_mono
        ((p4Q2PZ37BAH_contrast_cont D M hm _).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        (hI.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      intro t
      exact p4Q2PZ37BAK_contrast_joint_mean E nu (F t) N (hc1 t) hn a ha (hlo t) hnlo
    _ = ∫ x, (∫ t, Q t x ∂mu) ∂nu :=
      integral_integral_swap_of_hasCompactSupport (f := Q) (μ := mu) (ν := nu)
        hQ (HasCompactSupport.of_compactSpace _)
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with x
      exact p4Q2PZ37BAH_entropy_at_mean D mu (fun t => F t x) (hc2 x)

theorem p4Q2PZ37BAM_two_refresh_entropy (k : ℕ) (beta : ℝ) (S : Finset IE)
    (A U : Cfg) (e f : IE) (he : e ∈ S) (hf : f ∈ S) (hef : e ≠ f)
    (hU : Ext S A U) (g : Cfg → ℝ) (hg : Continuous g)
    (a : ℝ) (ha : 0 < a) (hlo : ∀ W, a ≤ g W) :
    BE beta {f} (R beta {e} g) U ≤
      (1+1/((k:ℝ)+1))*Alpha beta S A e f*Alpha beta S A f e*
        R beta {e} (BE beta {f} g) U +
      ((k:ℝ)+2)*(Alpha beta S A e f)^(k+1)*(Alpha beta S A e f-1)^2*
        R beta {f} (BE beta {e} g) U := by
  let mu := Law beta {e} U
  let nu := Law beta {f} U
  let P : (({e} : Finset IE) → G) → (({f} : Finset IE) → G) → ℝ :=
    fun t x => g (Patch {f} (Patch {e} U t) x)
  let M : (({e} : Finset IE) → G) → ℝ := fun t => ∫ x, P t x ∂nu
  let N : (({f} : Finset IE) → G) → ℝ := fun x => ∫ t, P t x ∂mu
  let H : (({f} : Finset IE) → G) → ℝ := fun x => R beta {e} g (Patch {f} U x)
  let Q : (({e} : Finset IE) → G) → (({f} : Finset IE) → G) → ℝ :=
    fun t x => Contrast (P t x) (M t)
  let m := ∫ t, M t ∂mu
  let alpha := Alpha beta S A e f
  let b := Alpha beta S A f e
  let L : ℝ := 1+1/((k:ℝ)+1)
  let C : ℝ := ((k:ℝ)+2)*alpha^k*(alpha-1)^2
  let E0 := FEnt {e} mu M
  have ha0 : 0 ≤ alpha := (le_trans zero_le_one (p4Q2PZ37AZZ_alpha_bounds beta S A e f).1)
  have hb0 : 0 ≤ b := (le_trans zero_le_one (p4Q2PZ37AZZ_alpha_bounds beta S A f e).1)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hp (D : Finset IE) (W : Cfg) : Continuous (Patch D W) :=
    (p4Q2PZ37AYF_patch_cont D).comp (continuous_const.prodMk continuous_id)
  have hother (d : IE) (y : ({d} : Finset IE) → G) (j : IE) (hj : j ≠ d) :
      Patch {d} U y j = U j := by
    simp [p4Q2PZ37AYF_patch, Finset.mem_singleton, hj]
  have hext (d : IE) (hd : d ∈ S) (y : ({d} : Finset IE) → G) :
      Ext S A (Patch {d} U y) := by
    intro j hj
    have hjd : j ≠ d := fun h => hj (h ▸ hd)
    exact (hother d y j hjd).trans (hU j hj)
  have hcomm (t : ({e} : Finset IE) → G) (x : ({f} : Finset IE) → G) :
      Patch {e} (Patch {f} U x) t = Patch {f} (Patch {e} U t) x := by
    funext j
    by_cases hje : j = e
    · subst j
      simp [p4Q2PZ37AYF_patch, Finset.mem_singleton, hef]
    · by_cases hjf : j = f
      · subst j
        simp [p4Q2PZ37AYF_patch, Finset.mem_singleton, Ne.symm hef]
      · simp [p4Q2PZ37AYF_patch, Finset.mem_singleton, hje, hjf]
  have hP : Continuous (fun p : (({e} : Finset IE) → G) ×
      (({f} : Finset IE) → G) => P p.1 p.2) :=
    hg.comp ((p4Q2PZ37AYF_patch_cont {f}).comp
      (((hp {e} U).comp continuous_fst).prodMk continuous_snd))
  have hP1 (t : ({e} : Finset IE) → G) : Continuous (P t) :=
    hP.comp (continuous_const.prodMk continuous_id)
  have hP2 (x : ({f} : Finset IE) → G) : Continuous (fun t => P t x) :=
    hP.comp (continuous_id.prodMk continuous_const)
  have hPs : Continuous (fun p : (({f} : Finset IE) → G) ×
      (({e} : Finset IE) → G) => P p.2 p.1) :=
    hP.comp (continuous_snd.prodMk continuous_fst)
  have hmcont : Continuous M := p4Q2PZ37BAM_mean_cont {e} {f} nu P hP
  have hncont : Continuous N :=
    p4Q2PZ37BAM_mean_cont {f} {e} mu (fun x t => P t x) hPs
  have hMlo (t : ({e} : Finset IE) → G) : a ≤ M t :=
    p4Q2PZ37BAM_mean_lower {f} nu (P t) (hP1 t) a (fun x => hlo _)
  have hmpos : 0 < m :=
    p4Q2PZ37BAH_mean_positive {e} mu M hmcont a ha hMlo
  have hM' : Continuous (fun p : (({e} : Finset IE) → G) ×
      (({f} : Finset IE) → G) => M p.1) := hmcont.comp continuous_fst
  have hQ : Continuous (fun p : (({e} : Finset IE) → G) ×
      (({f} : Finset IE) → G) => Q p.1 p.2) :=
    ((Real.continuous_mul_log.comp hP).sub (Real.continuous_mul_log.comp hM')).sub
      ((continuous_const.add (hM'.log (fun p => (ha.trans_le (hMlo p.1)).ne'))).mul
        (hP.sub hM'))
  have hQ1 (t : ({e} : Finset IE) → G) : Continuous (Q t) :=
    hQ.comp (continuous_const.prodMk continuous_id)
  have hQ2 (x : ({f} : Finset IE) → G) : Continuous (fun t => Q t x) :=
    hQ.comp (continuous_id.prodMk continuous_const)
  have hQpos (t : ({e} : Finset IE) → G) (x : ({f} : Finset IE) → G) :
      0 ≤ Q t x := p4Q2PZ37BAH_contrast_nonneg _ _
        (ha.trans_le (hlo _)) (ha.trans_le (hMlo t))
  have hQs : Continuous (fun p : (({f} : Finset IE) → G) ×
      (({e} : Finset IE) → G) => Q p.2 p.1) :=
    hQ.comp (continuous_snd.prodMk continuous_fst)
  have hIQ1 := p4Q2PZ37BAM_mean_cont {e} {f} nu Q hQ
  have hIQ2 := p4Q2PZ37BAM_mean_cont {f} {e} mu (fun x t => Q t x) hQs
  have hRc := p4Q2PZ37AZF_refresh_cont beta {e} g hg
  have hRlo (W : Cfg) : a ≤ R beta {e} g W :=
    p4Q2PZ37AZY_refresh_lower beta {e} g hg a hlo W
  have hH : Continuous H := hRc.comp (hp {f} U)
  have hHlo (x : ({f} : Finset IE) → G) : a ≤ H x := hRlo _
  have hRe (x : ({f} : Finset IE) → G) :
      H x = ∫ t, P t x ∂Law beta {e} (Patch {f} U x) := by
    change R beta {e} g (Patch {f} U x) = _
    rw [p4Q2PZ37BAI_refresh_fiber beta {e} (Patch {f} U x) g hg]
    apply integral_congr_ae
    filter_upwards [] with t
    change g (Patch {e} (Patch {f} U x) t) = g (Patch {f} (Patch {e} U t) x)
    rw [hcomm t x]
  have hlocal (x : ({f} : Finset IE) → G) :
      Contrast (H x) m ≤ (L*alpha)*(∫ t, Q t x ∂mu)+C*E0 := by
    have h1 := p4Q2PZ37BAL_law_two_observable_refined k beta S A (Patch {f} U x) U e f
      (hext f hf x) hU (hother f x) (fun t => P t x) M (hP2 x) hmcont a ha
      (fun t => hlo _) hMlo
    have h2 := p4Q2PZ37BAH_law_compare_nonneg beta S A (Patch {f} U x) U e f
      (hext f hf x) hU (hother f x) (fun t => Q t x) (hQ2 x) (fun t => hQpos t x)
    calc
      _ = Contrast (∫ t, P t x ∂Law beta {e} (Patch {f} U x)) m := by rw [hRe x]
      _ ≤ L*(∫ t, Q t x ∂Law beta {e} (Patch {f} U x))+C*E0 := h1
      _ ≤ L*(alpha*(∫ t, Q t x ∂mu))+C*E0 :=
        add_le_add (mul_le_mul_of_nonneg_left h2 hL) le_rfl
      _ = _ := by rw [mul_assoc L alpha]
  have hBEf := p4Q2PZ37AZY_blockEntropy_cont beta {f} g hg a ha hlo
  have hBEe := p4Q2PZ37AZY_blockEntropy_cont beta {e} g hg a ha hlo
  have hfiber (t : ({e} : Finset IE) → G) :
      (∫ x, Q t x ∂nu) ≤ b*BE beta {f} g (Patch {e} U t) := by
    have h1 := p4Q2PZ37BAH_fiber_entropy_compare beta S A U (Patch {e} U t) f e
      hU (hext e he t) (fun j hj => (hother e t j hj).symm) (P t) (hP1 t) a ha (fun x => hlo _)
    rw [p4Q2PZ37BAH_block_entropy_fiber beta {f} (Patch {e} U t) g hg
      (fun W => ha.trans_le (hlo W))]
    calc
      _ = FEnt {f} nu (P t) := p4Q2PZ37BAH_entropy_at_mean {f} nu (P t) (hP1 t)
      _ ≤ _ := h1
  have hprimary : (∫ x, (∫ t, Q t x ∂mu) ∂nu) ≤
      b*R beta {e} (BE beta {f} g) U := by
    rw [p4Q2PZ37BAI_refresh_fiber beta {e} U (BE beta {f} g) hBEf]
    calc
      _ = ∫ t, (∫ x, Q t x ∂nu) ∂mu :=
        (integral_integral_swap_of_hasCompactSupport (f := Q) (μ := mu) (ν := nu)
          hQ (HasCompactSupport.of_compactSpace _)).symm
      _ ≤ ∫ t, b*BE beta {f} g (Patch {e} U t) ∂mu :=
        integral_mono (hIQ1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (((hBEf.comp (hp {e} U)).const_mul b).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)) hfiber
      _ = _ := integral_const_mul _ _
  have hphi : Continuous (fun p : (({f} : Finset IE) → G) ×
      (({e} : Finset IE) → G) => Phi (P p.2 p.1)) :=
    Real.continuous_mul_log.comp hPs
  have hEnt : Continuous (fun x => FEnt {e} mu (fun t => P t x)) :=
    (p4Q2PZ37BAM_mean_cont {f} {e} mu (fun x t => Phi (P t x)) hphi).sub
      (Real.continuous_mul_log.comp hncont)
  have hcrossFiber (x : ({f} : Finset IE) → G) :
      FEnt {e} mu (fun t => P t x) ≤ alpha*BE beta {e} g (Patch {f} U x) := by
    have h1 := p4Q2PZ37BAH_fiber_entropy_compare beta S A U (Patch {f} U x) e f
      hU (hext f hf x) (fun j hj => (hother f x j hj).symm) (fun t => P t x) (hP2 x)
      a ha (fun t => hlo _)
    have heq : (fun t => P t x) = fun t => g (Patch {e} (Patch {f} U x) t) := by
      funext t
      change g (Patch {f} (Patch {e} U t) x) = g (Patch {e} (Patch {f} U x) t)
      rw [hcomm t x]
    rw [p4Q2PZ37BAH_block_entropy_fiber beta {e} (Patch {f} U x) g hg
      (fun W => ha.trans_le (hlo W)), ← heq]
    exact h1
  have hcross : E0 ≤ alpha*R beta {f} (BE beta {e} g) U := by
    rw [p4Q2PZ37BAI_refresh_fiber beta {f} U (BE beta {e} g) hBEe]
    calc
      _ ≤ ∫ x, FEnt {e} mu (fun t => P t x) ∂nu :=
        p4Q2PZ37BAM_entropy_average {e} {f} mu nu P hP a ha (fun t x => hlo _)
      _ ≤ ∫ x, alpha*BE beta {e} g (Patch {f} U x) ∂nu :=
        integral_mono (hEnt.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (((hBEe.comp (hp {f} U)).const_mul alpha).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)) hcrossFiber
      _ = _ := integral_const_mul _ _
  have hI : Integrable (fun x => (L*alpha)*(∫ t, Q t x ∂mu)) nu :=
    (hIQ2.const_mul (L*alpha)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hConst : Integrable (fun _ : ({f} : Finset IE) → G => C*E0) nu := integrable_const _
  have hmaj : BE beta {f} (R beta {e} g) U ≤ ∫ x, Contrast (H x) m ∂nu := by
    rw [p4Q2PZ37BAH_block_entropy_fiber beta {f} U (R beta {e} g) hRc
      (fun W => ha.trans_le (hRlo W))]
    exact p4Q2PZ37BAH_entropy_le_contrast {f} nu H hH a ha hHlo m hmpos
  calc
    _ ≤ ∫ x, Contrast (H x) m ∂nu := hmaj
    _ ≤ ∫ x, (L*alpha)*(∫ t, Q t x ∂mu)+C*E0 ∂nu :=
      integral_mono ((p4Q2PZ37BAH_contrast_cont {f} H hH m).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) (hI.add hConst) hlocal
    _ = (L*alpha)*(∫ x, (∫ t, Q t x ∂mu) ∂nu)+C*E0 := by
      rw [integral_add hI hConst, integral_const_mul]
      simp
    _ ≤ (L*alpha)*(b*R beta {e} (BE beta {f} g) U)+
        C*(alpha*R beta {f} (BE beta {e} g) U) :=
      add_le_add (mul_le_mul_of_nonneg_left hprimary (mul_nonneg hL ha0))
        (mul_le_mul_of_nonneg_left hcross hC)
    _ = _ := by
      dsimp only [L,C,alpha,b]
      rw [pow_succ]
      ring

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAM_mean_cont
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAM_mean_lower
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAM_entropy_average
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAM_two_refresh_entropy
