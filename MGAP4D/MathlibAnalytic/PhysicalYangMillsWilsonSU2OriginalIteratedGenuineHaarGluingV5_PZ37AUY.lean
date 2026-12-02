import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalTypedFiniteIntertwinerNetworkV5_PZ37AUX
import Mathlib.Tactic

/-! AUY R1A candidate. Actual normalized SU(2) Haar integration at
internal serial cuts, with arbitrary character labels. All integrals
are entrywise on the original real tensor words. Distinct cuts are
integrated independently and recursively, not identified as the same
variable. This is an iterated-integral theorem for finite serial
networks, not a theorem about arbitrary branching lattice contractions
or a continuum transfer gap. -/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory
open scoped Topology Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 4000

local notation "G" => Matrix.specialUnitaryGroup (Fin 2) ℂ
local notation "Word" => p4Q2PZ37AUJ_Word
local notation "eta" => normalizedCompactHaar G
local notation "R" => p4Q2PZ37AUJ_tensor
local notation "P" => p4Q2PZ37AUS_channel
local notation "W" => p4Q2PZ37AUS_weight
local notation "Avg" => p4Q2PZ37AUO_average
local notation "IT" => p4Q2PZ37AUM_intertwines
local notation "D" => p4Q2PZ37AUW_block
local notation "Path" => p4Q2PZ37AUX_Path
local notation "Eval" => p4Q2PZ37AUX_eval
local notation "Ch" => p4Q2PZ37AUX_channel
local notation "Bd" => p4Q2PZ37AUX_bound
private abbrev AUYMat (m n : ℕ) := Matrix (Word m) (Word n) ℝ
local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2
local instance : IsProbabilityMeasure eta := normalizedCompactHaar_isProbabilityMeasure G

private theorem auy_integrable {f : G → ℝ} (hf : Continuous f) : Integrable f eta :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The actual matrix element of an integrated internal group action. -/
def p4Q2PZ37AUY_sandwich (k m n : ℕ) (B : AUYMat k m) (A : AUYMat m n)
    (f : G → ℝ) : AUYMat k n :=
  fun i l => ∫ g : G, f g * (B * R m g * A) i l ∂eta
local notation "Sand" => p4Q2PZ37AUY_sandwich

theorem p4Q2PZ37AUY_left_entry_cont (k m : ℕ) (B : AUYMat k m)
    (i : Word k) (l : Word m) : Continuous (fun g : G => (B * R m g) i l) := by
  simp only [Matrix.mul_apply]
  exact continuous_finset_sum _ (fun q _ => continuous_const.mul (p4Q2PZ37AUJ_tensor_cont m q l))

theorem p4Q2PZ37AUY_sandwich_entry_cont (k m n : ℕ) (B : AUYMat k m) (A : AUYMat m n)
    (i : Word k) (l : Word n) : Continuous (fun g : G => (B * R m g * A) i l) := by
  simp only [Matrix.mul_apply]
  exact continuous_finset_sum _ (fun q _ =>
    ((p4Q2PZ37AUY_left_entry_cont k m B i q).mul continuous_const))

theorem p4Q2PZ37AUY_sandwich_integrable (k m n : ℕ) (B : AUYMat k m) (A : AUYMat m n)
    (f : G → ℝ) (hf : Continuous f) (i : Word k) (l : Word n) :
    Integrable (fun g : G => f g * (B * R m g * A) i l) eta :=
  auy_integrable (hf.mul (p4Q2PZ37AUY_sandwich_entry_cont k m n B A i l))

/-- Genuine Haar integration and rectangular matrix contraction commute.
No intertwining hypothesis is needed for this entrywise identity. -/
theorem p4Q2PZ37AUY_sandwich_average (k m n : ℕ) (B : AUYMat k m) (A : AUYMat m n)
    (f : G → ℝ) (hf : Continuous f) : Sand k m n B A f = B * Avg m f * A := by
  symm
  rw [p4Q2PZ37AUO_average_left_mul k m B f hf]
  ext i l
  change (∑ q : Word m, (∫ g : G, f g * (B * R m g) i q ∂eta) * A q l) = _
  calc
    _ = ∑ q : Word m, ∫ g : G, (f g * (B * R m g) i q) * A q l ∂eta := by
      simp_rw [integral_mul_const]
    _ = ∫ g : G, ∑ q : Word m, (f g * (B * R m g) i q) * A q l ∂eta :=
      (integral_finset_sum _ (fun q _ => auy_integrable
        ((hf.mul (p4Q2PZ37AUY_left_entry_cont k m B i q)).mul continuous_const))).symm
    _ = _ := by
      unfold p4Q2PZ37AUY_sandwich
      apply integral_congr_ae
      apply ae_of_all
      intro g
      change (∑ q : Word m, (f g * (B * R m g) i q) * A q l) = f g * (B * R m g * A) i l
      rw [Matrix.mul_apply,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _hq
      ring

theorem p4Q2PZ37AUY_weighted_average (k m n j : ℕ) (B : AUYMat k m) (A : AUYMat m n) :
    Sand k m n B A (W j) = B * P m j * A :=
  p4Q2PZ37AUY_sandwich_average k m n B A (W j) (p4Q2PZ37AUS_weight_cont j)

theorem p4Q2PZ37AUY_weighted_glue (k m n j : ℕ) (B : AUYMat k m) (A : AUYMat m n)
    (hB : IT k m B) (hA : IT m n A) :
    Sand k m n B A (W j) = D k m j B * D m n j A := by
  rw [p4Q2PZ37AUY_weighted_average,
    p4Q2PZ37AUW_block_right k m j B hB,p4Q2PZ37AUW_block_left m n j A hA]
  calc
    _ = B * (P m j * A) := Matrix.mul_assoc _ _ _
    _ = B * ((P m j * P m j) * A) := by rw [p4Q2PZ37AUU_channel_idempotent m j]
    _ = _ := by simp only [Matrix.mul_assoc]

theorem p4Q2PZ37AUY_haar_glue {k m n : ℕ} (B : Path k m) (A : Path m n) :
    Sand k m n (Eval B) (Eval A) (fun _ => 1) = Ch 0 B * Ch 0 A := by
  rw [← p4Q2PZ37AUS_weight_zero,
    p4Q2PZ37AUY_weighted_glue k m n 0 (Eval B) (Eval A)
      (p4Q2PZ37AUX_eval_inter B) (p4Q2PZ37AUX_eval_inter A),
    ← p4Q2PZ37AUX_channel_eq_block 0 B, ← p4Q2PZ37AUX_channel_eq_block 0 A]

theorem p4Q2PZ37AUY_path_weighted_glue {k m n : ℕ} (B : Path k m) (A : Path m n) (j : ℕ) :
    Sand k m n (Eval B) (Eval A) (W j) = Ch j B * Ch j A := by
  rw [p4Q2PZ37AUY_weighted_glue k m n j (Eval B) (Eval A)
      (p4Q2PZ37AUX_eval_inter B) (p4Q2PZ37AUX_eval_inter A),
    ← p4Q2PZ37AUX_channel_eq_block j B, ← p4Q2PZ37AUX_channel_eq_block j A]

theorem p4Q2PZ37AUY_sum_weighted_glue {k m n : ℕ} (B : Path k m) (A : Path m n) :
    Eval B * Eval A = ∑ j ∈ Finset.range (min (Bd B) (Bd A)+1),
      Sand k m n (Eval B) (Eval A) (W j) := by
  simp_rw [p4Q2PZ37AUY_path_weighted_glue B A]
  exact p4Q2PZ37AUX_glue_bottleneck B A

theorem p4Q2PZ37AUY_weighted_trace {m n : ℕ} (B : Path n m) (A : Path m n) (j : ℕ) :
    (∫ g : G, W j g * (Eval B * R m g * Eval A).trace ∂eta) = (Ch j B * Ch j A).trace := by
  rw [← p4Q2PZ37AUY_path_weighted_glue B A j]
  unfold p4Q2PZ37AUY_sandwich Matrix.trace
  simp only [Matrix.diag_apply]
  simp_rw [Finset.mul_sum]
  exact integral_finset_sum _ (fun i _ => p4Q2PZ37AUY_sandwich_integrable n m n
    (Eval B) (Eval A) (W j) (p4Q2PZ37AUS_weight_cont j) i i)

theorem p4Q2PZ37AUY_block_of_projector (m j l : ℕ) :
    D m m j (P m l) = if j=l then P m j else 0 := by
  rw [p4Q2PZ37AUW_block_right m m j (P m l) (p4Q2PZ37AUS_channel_inter m l)]
  by_cases h : j = l
  · rw [if_pos h]
    subst l
    exact p4Q2PZ37AUU_channel_idempotent m j
  · rw [if_neg h]
    exact p4Q2PZ37AUU_channel_orthogonal m l j (Ne.symm h)

theorem p4Q2PZ37AUY_projected_glue_inter (k m n l : ℕ) (B : AUYMat k m) (A : AUYMat m n)
    (hB : IT k m B) (hA : IT m n A) : IT k n (B * P m l * A) :=
  p4Q2PZ37AUM_inter_comp k m n (B * P m l) A
    (p4Q2PZ37AUM_inter_comp k m m B (P m l) hB (p4Q2PZ37AUS_channel_inter m l)) hA

theorem p4Q2PZ37AUY_projected_glue_block (k m n j l : ℕ) (B : AUYMat k m) (A : AUYMat m n)
    (hB : IT k m B) (hA : IT m n A) :
    D k n j (B * P m l * A) = if j=l then D k m j B * D m n j A else 0 := by
  rw [← p4Q2PZ37AUW_block_comp k m n j (B * P m l) A
      (p4Q2PZ37AUM_inter_comp k m m B (P m l) hB (p4Q2PZ37AUS_channel_inter m l)) hA,
    ← p4Q2PZ37AUW_block_comp k m m j B (P m l) hB (p4Q2PZ37AUS_channel_inter m l),
    p4Q2PZ37AUY_block_of_projector]
  by_cases h : j=l
  · simp only [if_pos h,p4Q2PZ37AUW_block_supported_right]
  · simp only [if_neg h,Matrix.mul_zero,Matrix.zero_mul]

/-- A finite tree of independently integrated serial cuts; a leaf is an
already typed genuine serial network. Each join carries its own weight. -/
inductive p4Q2PZ37AUY_Cuts : ℕ → ℕ → Type
  | leaf {m n : ℕ} (C : Path m n) : p4Q2PZ37AUY_Cuts m n
  | join {k m n : ℕ} (l : ℕ) (B : p4Q2PZ37AUY_Cuts k m)
      (A : p4Q2PZ37AUY_Cuts m n) : p4Q2PZ37AUY_Cuts k n
local notation "Cuts" => p4Q2PZ37AUY_Cuts

/-- Iterated entrywise integrals, each over the genuine normalized Haar measure. -/
def p4Q2PZ37AUY_integralEval {m n : ℕ} : Cuts m n → AUYMat m n
  | .leaf C => Eval C
  | @p4Q2PZ37AUY_Cuts.join k e d l B A =>
    Sand k e d (p4Q2PZ37AUY_integralEval B) (p4Q2PZ37AUY_integralEval A) (W l)
local notation "IE" => p4Q2PZ37AUY_integralEval

def p4Q2PZ37AUY_projectEval {m n : ℕ} : Cuts m n → AUYMat m n
  | .leaf C => Eval C
  | @p4Q2PZ37AUY_Cuts.join _ e _ l B A =>
    p4Q2PZ37AUY_projectEval B * P e l * p4Q2PZ37AUY_projectEval A
local notation "PE" => p4Q2PZ37AUY_projectEval

theorem p4Q2PZ37AUY_integral_eq_projection {m n : ℕ} (C : Cuts m n) : IE C = PE C := by
  induction C with
  | leaf C => rfl
  | @join k e d l B A ihB ihA =>
    change Sand k e d (IE B) (IE A) (W l) = PE B * P e l * PE A
    rw [p4Q2PZ37AUY_weighted_average,ihB,ihA]

theorem p4Q2PZ37AUY_project_inter {m n : ℕ} (C : Cuts m n) : IT m n (PE C) := by
  induction C with
  | leaf C => exact p4Q2PZ37AUX_eval_inter C
  | @join k e d l B A ihB ihA =>
    exact p4Q2PZ37AUY_projected_glue_inter k e d l (PE B) (PE A) ihB ihA

theorem p4Q2PZ37AUY_integral_inter {m n : ℕ} (C : Cuts m n) : IT m n (IE C) := by
  rw [p4Q2PZ37AUY_integral_eq_projection]
  exact p4Q2PZ37AUY_project_inter C

/-- Erase only inserted internal weights, retaining the typed path. -/
def p4Q2PZ37AUY_erase {m n : ℕ} : Cuts m n → Path m n
  | .leaf C => C
  | @p4Q2PZ37AUY_Cuts.join k e d _ B A =>
    p4Q2PZ37AUX_Path.compose k e d (p4Q2PZ37AUY_erase B) (p4Q2PZ37AUY_erase A)
local notation "Erase" => p4Q2PZ37AUY_erase

/-- All integrated serial cuts must select the same channel. -/
def p4Q2PZ37AUY_accept (j : ℕ) {m n : ℕ} : Cuts m n → Prop
  | .leaf _ => True
  | .join l B A => j = l ∧ p4Q2PZ37AUY_accept j B ∧ p4Q2PZ37AUY_accept j A
local notation "Accept" => p4Q2PZ37AUY_accept

theorem p4Q2PZ37AUY_project_block {m n : ℕ} (C : Cuts m n) (j : ℕ) :
    D m n j (PE C) = if Accept j C then Ch j (Erase C) else 0 := by
  induction C with
  | leaf C =>
    have h : Accept j (p4Q2PZ37AUY_Cuts.leaf C) := trivial
    rw [if_pos h]
    exact (p4Q2PZ37AUX_channel_eq_block j C).symm
  | @join k e d l B A ihB ihA =>
    simp only [p4Q2PZ37AUY_projectEval,p4Q2PZ37AUY_accept,p4Q2PZ37AUY_erase,
      p4Q2PZ37AUX_channel]
    rw [p4Q2PZ37AUY_projected_glue_block k e d j l (PE B) (PE A)
      (p4Q2PZ37AUY_project_inter B) (p4Q2PZ37AUY_project_inter A),ihB,ihA]
    by_cases h : j=l
    · by_cases hb : Accept j B
      · by_cases ha : Accept j A
        · have hc : j=l ∧ Accept j B ∧ Accept j A := ⟨h,hb,ha⟩
          simp only [if_pos h,if_pos hb,if_pos ha,if_pos hc]
        · have hc : ¬ (j=l ∧ Accept j B ∧ Accept j A) := fun x => ha x.2.2
          simp only [if_pos h,if_pos hb,if_neg ha,if_neg hc,Matrix.mul_zero]
      · have hc : ¬ (j=l ∧ Accept j B ∧ Accept j A) := fun x => hb x.2.1
        simp only [if_pos h,if_neg hb,if_neg hc,Matrix.zero_mul]
    · have hc : ¬ (j=l ∧ Accept j B ∧ Accept j A) := fun x => h x.1
      simp only [if_neg h,if_neg hc]

theorem p4Q2PZ37AUY_integral_block {m n : ℕ} (C : Cuts m n) (j : ℕ) :
    D m n j (IE C) = if Accept j C then Ch j (Erase C) else 0 := by
  rw [p4Q2PZ37AUY_integral_eq_projection,p4Q2PZ37AUY_project_block]

/-- All incompatible cuts force zero, not an unobserved residual. -/
theorem p4Q2PZ37AUY_incompatible_zero {m n : ℕ} (C : Cuts m n)
    (h : ∀ j : ℕ, ¬ Accept j C) : IE C = 0 := by
  calc
    _ = ∑ j ∈ Finset.range (n+1), D m n j (IE C) :=
      p4Q2PZ37AUW_reconstruct_source m n (IE C) (p4Q2PZ37AUY_integral_inter C)
    _ = _ := by
      apply Finset.sum_eq_zero
      intro j _hj
      rw [p4Q2PZ37AUY_integral_block,if_neg (h j)]

/-- A complete finite expansion, bounded by every cut in the erased path. -/
theorem p4Q2PZ37AUY_integral_reconstruct {m n : ℕ} (C : Cuts m n) :
    IE C = ∑ j ∈ Finset.range (Bd (Erase C)+1),
      if Accept j C then Ch j (Erase C) else 0 := by
  have hs : Finset.range (Bd (Erase C)+1) ⊆ Finset.range (n+1) :=
    Finset.range_mono (Nat.succ_le_succ (p4Q2PZ37AUX_bound_source (Erase C)))
  have hz : ∀ j ∈ Finset.range (n+1), j ∉ Finset.range (Bd (Erase C)+1) →
      (if Accept j C then Ch j (Erase C) else 0) = 0 := by
    intro j _hj hnot
    have h' : ¬ j < Bd (Erase C)+1 := fun h => hnot (Finset.mem_range.mpr h)
    have h : Bd (Erase C) < j := by omega
    rw [p4Q2PZ37AUX_channel_above j (Erase C) h]
    split_ifs <;> rfl
  calc
    _ = ∑ j ∈ Finset.range (n+1), D m n j (IE C) :=
      p4Q2PZ37AUW_reconstruct_source m n (IE C) (p4Q2PZ37AUY_integral_inter C)
    _ = ∑ j ∈ Finset.range (n+1), if Accept j C then Ch j (Erase C) else 0 := by
      simp_rw [p4Q2PZ37AUY_integral_block]
    _ = _ := (Finset.sum_subset hs hz).symm

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUY_sandwich
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUY_left_entry_cont
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUY_sandwich_entry_cont
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUY_sandwich_integrable
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUY_sandwich_average
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUY_weighted_average
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUY_weighted_glue
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUY_haar_glue
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUY_path_weighted_glue
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUY_sum_weighted_glue
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUY_weighted_trace
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUY_block_of_projector
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUY_projected_glue_inter
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUY_projected_glue_block
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUY_Cuts
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUY_integralEval
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUY_projectEval
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUY_integral_eq_projection
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUY_project_inter
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUY_integral_inter
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUY_erase
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUY_accept
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUY_project_block
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUY_integral_block
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUY_incompatible_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUY_integral_reconstruct
