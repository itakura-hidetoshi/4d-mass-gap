import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineRootedForestDecorationV5_PZ37AXH
import Mathlib.Tactic

/-! Remove the actual root-frame and component-order multiplicities.
All profiles and degrees have finite bounds from the actual nonroot
vertex set. An incompatible profile has an empty frame fiber, rather
than an identification of different components. Combine AXH's genuine
weighted decoration equivalence with exact finite normalization. No
infinite-volume, absolute-convergence or continuum assertion. -/
namespace MGAP4D.MathlibAnalytic
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 5000

local notation "TopG" => p4Q2PZ37AXE_ambient
local notation "NR" => p4Q2PZ37AXB_Nonroot
local notation "Data" => p4Q2PZ37AXD_Data
local notation "Forest" => p4Q2PZ37AXD_Forest
local notation "Local" => p4Q2PZ37AXD_Local
local notation "Attach" => p4Q2PZ37AXD_Attach
local notation "Frame" => p4Q2PZ37AXF_Frame
local notation "PV" => p4Q2PZ37AXG_Vertices
local notation "CCodes" => p4Q2PZ37AXG_ChildCodes
local notation "Decorated" => p4Q2PZ37AXG_Decorated
local notation "Ordered" => p4Q2PZ37AXH_Ordered
local notation "AllOrd" => p4Q2PZ37AXH_AllOrdered
local notation "Actual" => p4Q2PZ37AXG_actualData

variable {k d : ℕ} (r : Fin k)

local instance (H : SimpleGraph (Fin k)) (r : Fin k) : Fintype (Forest H r) :=
  Fintype.ofFinite _
local instance (F : SimpleGraph (NR r)) : Fintype F.ConnectedComponent := Fintype.ofFinite _
local instance (F : SimpleGraph (NR r)) (c : F.ConnectedComponent) : Fintype c := Fintype.ofFinite _
local instance (H : SimpleGraph (Fin k)) (r : Fin k) (F : Forest H r)
    (c : F.1.ConnectedComponent) : Fintype (Local H r F c) := Fintype.ofFinite _
local instance (H : SimpleGraph (Fin k)) (r : Fin k) (F : Forest H r) :
    Fintype (Attach H r F) := by
  unfold p4Q2PZ37AXD_Attach
  infer_instance
local instance (H : SimpleGraph (Fin k)) (r : Fin k) : Fintype (Data H r) := by
  unfold p4Q2PZ37AXD_Data
  infer_instance

abbrev p4Q2PZ37AXI_Profile (k d : ℕ) := Fin d → Fin k
local notation "BP" => p4Q2PZ37AXI_Profile

def p4Q2PZ37AXI_values (p : BP k d) : Fin d → ℕ := fun i => (p i).val
local notation "Sizes" => p4Q2PZ37AXI_values

def p4Q2PZ37AXI_frameMass (s : Fin d → ℕ) : ℝ :=
  ∏ i : Fin d, (Nat.factorial (s i) : ℝ)
local notation "Mass" => p4Q2PZ37AXI_frameMass

theorem p4Q2PZ37AXI_mass_pos (s : Fin d → ℕ) : 0 < Mass s := by
  unfold p4Q2PZ37AXI_frameMass
  apply Finset.prod_pos
  intro i _
  exact_mod_cast Nat.factorial_pos (s i)

theorem p4Q2PZ37AXI_nonroot_card : Fintype.card (NR r) = k-1 := by
  rw [Fintype.card_subtype_compl (fun v : Fin k => v = r),
    Fintype.card_subtype_eq, Fintype.card_fin]

theorem p4Q2PZ37AXI_degree_lt (D : Data (TopG k) r) :
    Fintype.card D.1.1.ConnectedComponent < k := by
  have h := Fintype.card_le_of_surjective D.1.1.connectedComponentMk
    (by intro c; obtain ⟨v,hv⟩ := c.exists_rep; exact ⟨v,hv⟩)
  rw [p4Q2PZ37AXI_nonroot_card r] at h
  have hk := r.isLt
  omega

theorem p4Q2PZ37AXI_component_lt (D : Data (TopG k) r) (c : D.1.1.ConnectedComponent) :
    Fintype.card c - 1 < k := by
  have h := Fintype.card_le_of_injective (Subtype.val : c → NR r) Subtype.val_injective
  rw [p4Q2PZ37AXI_nonroot_card r] at h
  have hk := r.isLt
  omega

def p4Q2PZ37AXI_actualProfile (D : Data (TopG k) r)
    (o : Fin d ≃ D.1.1.ConnectedComponent) : BP k d :=
  fun i => ⟨Fintype.card (o i)-1,p4Q2PZ37AXI_component_lt r D (o i)⟩
local notation "AP" => p4Q2PZ37AXI_actualProfile

theorem p4Q2PZ37AXI_actual_size (D : Data (TopG k) r)
    (o : Fin d ≃ D.1.1.ConnectedComponent) (i : Fin d) :
    Fintype.card (o i) = Sizes (AP r D o) i + 1 := by
  have hp : 0 < Fintype.card (o i) :=
    Fintype.card_pos_iff.mpr ⟨(D.2 (o i)).1⟩
  change Fintype.card (o i) = Fintype.card (o i)-1+1
  omega

abbrev p4Q2PZ37AXI_FrameFamily (D : Data (TopG k) r)
    (o : Fin d ≃ D.1.1.ConnectedComponent) (p : BP k d) :=
  ∀ i : Fin d, Frame (Sizes p i) (D.2 (o i)).1
local notation "FF" => p4Q2PZ37AXI_FrameFamily

theorem p4Q2PZ37AXI_profile_unique (D : Data (TopG k) r)
    (o : Fin d ≃ D.1.1.ConnectedComponent) (p : BP k d) (f : FF r D o p) :
    p = AP r D o := by
  funext i
  apply Fin.ext
  have h : Fintype.card (Fin (Sizes p i+1)) = Fintype.card (o i) :=
    Fintype.card_congr (f i).1
  rw [Fintype.card_fin] at h
  change (p i).val = Fintype.card (o i)-1
  change (p i).val + 1 = Fintype.card (o i) at h
  omega

theorem p4Q2PZ37AXI_actual_frame_card (D : Data (TopG k) r)
    (o : Fin d ≃ D.1.1.ConnectedComponent) :
    (Fintype.card (FF r D o (AP r D o)) : ℝ) = Mass (Sizes (AP r D o)) := by
  have hc := p4Q2PZ37AXH_frame_family_card (Sizes (AP r D o)) r D o
    (p4Q2PZ37AXI_actual_size r D o)
  have bridge (a b : Fintype (FF r D o (AP r D o))) :
      @Fintype.card _ a = @Fintype.card _ b :=
    @Fintype.card_congr _ _ a b (Equiv.refl _)
  have hh : Fintype.card (FF r D o (AP r D o)) =
      ∏ i : Fin d, Nat.factorial (Sizes (AP r D o) i) :=
    (bridge _ _).trans hc
  rw [hh]
  push_cast
  rfl

theorem p4Q2PZ37AXI_frame_fiber_sum (D : Data (TopG k) r)
    (o : Fin d ≃ D.1.1.ConnectedComponent) (p : BP k d) (w : ℝ) :
    (∑ _f : FF r D o p, w / Mass (Sizes p)) =
      if p = AP r D o then w else 0 := by
  by_cases h : p = AP r D o
  · subst p
    rw [if_pos rfl]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [p4Q2PZ37AXI_actual_frame_card r D o]
    field_simp [ne_of_gt (p4Q2PZ37AXI_mass_pos (Sizes (AP r D o)))]
  · haveI : IsEmpty (FF r D o p) :=
      ⟨fun f => h (p4Q2PZ37AXI_profile_unique r D o p f)⟩
    simp [h]

theorem p4Q2PZ37AXI_fixed_degree_sum (D : Data (TopG k) r) (w : ℝ) :
    (∑ p : BP k d, ∑ _z : Ordered (Sizes p) r D, w / Mass (Sizes p)) =
      (Fintype.card (Fin d ≃ D.1.1.ConnectedComponent) : ℝ) * w := by
  calc
    _ = ∑ p : BP k d, ∑ o : Fin d ≃ D.1.1.ConnectedComponent,
        ∑ _f : FF r D o p, w / Mass (Sizes p) := by
      apply Finset.sum_congr rfl
      intro p _
      exact Fintype.sum_sigma' (fun o (_f : FF r D o p) => w / Mass (Sizes p))
    _ = ∑ o : Fin d ≃ D.1.1.ConnectedComponent, ∑ p : BP k d,
        ∑ _f : FF r D o p, w / Mass (Sizes p) := Finset.sum_comm
    _ = ∑ _o : Fin d ≃ D.1.1.ConnectedComponent, w := by
      apply Finset.sum_congr rfl
      intro o _
      simp only [p4Q2PZ37AXI_frame_fiber_sum]
      simp
    _ = _ := by simp

theorem p4Q2PZ37AXI_ordering_card (D : Data (TopG k) r) :
    Fintype.card (Fin d ≃ D.1.1.ConnectedComponent) =
      if d = Fintype.card D.1.1.ConnectedComponent then Nat.factorial d else 0 := by
  by_cases h : d = Fintype.card D.1.1.ConnectedComponent
  · let e : Fin d ≃ D.1.1.ConnectedComponent :=
      Fintype.equivOfCardEq (by simpa only [Fintype.card_fin] using h)
    rw [if_pos h, Fintype.card_equiv e, Fintype.card_fin]
  · haveI : IsEmpty (Fin d ≃ D.1.1.ConnectedComponent) :=
      ⟨fun e => h (by simpa only [Fintype.card_fin] using Fintype.card_congr e)⟩
    simp [h]

theorem p4Q2PZ37AXI_forest_normalized (D : Data (TopG k) r) (w : ℝ) :
    (∑ j : Fin k, (∑ p : BP k j.val, ∑ _z : Ordered (Sizes p) r D,
      w / Mass (Sizes p)) / (Nat.factorial j.val : ℝ)) = w := by
  let j0 : Fin k := ⟨Fintype.card D.1.1.ConnectedComponent,p4Q2PZ37AXI_degree_lt r D⟩
  calc
    _ = ∑ j : Fin k, if j = j0 then w else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      rw [p4Q2PZ37AXI_fixed_degree_sum r D w,p4Q2PZ37AXI_ordering_card r D]
      by_cases h : j = j0
      · subst j
        have hh : j0.val = Fintype.card D.1.1.ConnectedComponent := rfl
        rw [if_pos hh,if_pos rfl]
        field_simp [show (Nat.factorial j0.val : ℝ) ≠ 0 by positivity]
      · have hh : j.val ≠ Fintype.card D.1.1.ConnectedComponent :=
          fun hv => h (Fin.ext hv)
        rw [if_neg hh,if_neg h]
        simp
    _ = _ := by simp

theorem p4Q2PZ37AXI_all_profile_sum (w : Data (TopG k) r → ℝ) :
    (∑ D : Data (TopG k) r, w D) =
      ∑ j : Fin k, ∑ p : BP k j.val,
        (∑ D : Data (TopG k) r, ∑ _z : Ordered (Sizes p) r D,
          w D / Mass (Sizes p)) / (Nat.factorial j.val : ℝ) := by
  calc
    _ = ∑ D : Data (TopG k) r, ∑ j : Fin k,
        (∑ p : BP k j.val, ∑ _z : Ordered (Sizes p) r D,
          w D / Mass (Sizes p)) / (Nat.factorial j.val : ℝ) :=
      Finset.sum_congr rfl (fun D _ => (p4Q2PZ37AXI_forest_normalized r D (w D)).symm)
    _ = ∑ j : Fin k, ∑ D : Data (TopG k) r,
        (∑ p : BP k j.val, ∑ _z : Ordered (Sizes p) r D,
          w D / Mass (Sizes p)) / (Nat.factorial j.val : ℝ) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.sum_div,Finset.sum_comm,Finset.sum_div]

section Genuine
local notation "Plaquette" => PeriodicHypercubicPlaquette
local notation "Edge" => PeriodicHypercubicEdge
local notation "G" => Matrix.specialUnitaryGroup (Fin 2) ℂ
local notation "L" => p4Q2PZ37AXE_Label
local notation "Weight" => p4Q2PZ37AWW_weight
local notation "Incompat" => p4Q2PZ37AWW_incompatible
local notation "RM" => p4Q2PZ37AXE_rootedMajorant
local notation "FW" => p4Q2PZ37AXH_forestWeight
local notation "CW" => p4Q2PZ37AXH_codeWeight
local notation "Code" => p4Q2PZ37AXD_Code
variable {n : ℕ}

local instance {j : ℕ} : Fintype (Code (TopG j)) := Fintype.ofFinite _
local instance (s : Fin d → ℕ) : Fintype (Decorated s (NR r)) := Fintype.ofFinite _

theorem p4Q2PZ37AXI_ordered_weight_sum [NeZero n]
    (s : Fin d → ℕ) (u : Finset (Plaquette n → ℕ)) (root : Plaquette n → ℕ)
    (beta eta : ℝ) (S : Finset (Edge n)) (A : Edge n → G) :
    (∑ D : Data (TopG k) r, ∑ _z : Ordered s r D, FW r u D root beta eta S A) =
      ∑ q : (PV s ≃ NR r) × CCodes s, CW s u q.2 root beta eta S A := by
  let e : AllOrd s r ≃ Decorated s (NR r) :=
    (p4Q2PZ37AXH_allFrameEquiv s r).trans (p4Q2PZ37AXH_coordinateEquiv s r)
  calc
    _ = ∑ z : AllOrd s r, FW r u z.1 root beta eta S A :=
      (Fintype.sum_sigma' (fun D (_z : Ordered s r D) => FW r u D root beta eta S A)).symm
    _ = ∑ z : AllOrd s r, FW r u (Actual s r (e z).1 (e z).2) root beta eta S A := by
      apply Finset.sum_congr rfl
      intro z _
      have h := p4Q2PZ37AXH_actual_of_coordinate s r z.1
        (p4Q2PZ37AXH_unframe s r z.1 z.2)
      change FW r u z.1 root beta eta S A =
        FW r u (Actual s r (p4Q2PZ37AXH_unframe s r z.1 z.2).1
          (p4Q2PZ37AXH_profile s r z.1 (p4Q2PZ37AXH_unframe s r z.1 z.2))) root beta eta S A
      rw [h]
    _ = ∑ z : Decorated s (NR r), FW r u (Actual s r z.1 z.2) root beta eta S A :=
      e.sum_comp (fun z : Decorated s (NR r) =>
        FW r u (Actual s r z.1 z.2) root beta eta S A)
    _ = _ := p4Q2PZ37AXH_decorated_weight_sum s r u root beta eta S A

theorem p4Q2PZ37AXI_coordinate_card (s : Fin d → ℕ) :
    Fintype.card (PV s ≃ NR r) =
      if (∑ i : Fin d, (s i+1)) = k-1 then Nat.factorial (k-1) else 0 := by
  by_cases h : (∑ i : Fin d, (s i+1)) = k-1
  · let e : PV s ≃ NR r := Fintype.equivOfCardEq (by
      rw [p4Q2PZ37AXG_vertex_card,p4Q2PZ37AXI_nonroot_card r]
      exact h)
    rw [if_pos h]
    have hc := p4Q2PZ37AXG_coordinate_count s e
    have bridge (a b : Fintype (PV s ≃ NR r)) :
        @Fintype.card _ a = @Fintype.card _ b :=
      @Fintype.card_congr _ _ a b (Equiv.refl _)
    exact (bridge _ _).trans (hc.trans (congrArg Nat.factorial h))
  · haveI : IsEmpty (PV s ≃ NR r) := ⟨fun e => h (by
      have he := Fintype.card_congr e
      rw [p4Q2PZ37AXG_vertex_card,p4Q2PZ37AXI_nonroot_card r] at he
      exact he)⟩
    simp [h]

def p4Q2PZ37AXI_branch [NeZero n] (u : Finset (Plaquette n → ℕ))
    (root : Plaquette n → ℕ) (beta eta : ℝ) (S : Finset (Edge n))
    (A : Edge n → G) (m : ℕ) : ℝ :=
  ∑ p : L u, if Incompat root p.1 then
    Weight beta eta p.1 S A * RM u (0 : Fin (m+1)) p.1 beta eta S A else 0
local notation "Branch" => p4Q2PZ37AXI_branch

theorem p4Q2PZ37AXI_child_factor [NeZero n]
    (s : Fin d → ℕ) (u : Finset (Plaquette n → ℕ)) (root : Plaquette n → ℕ)
    (beta eta : ℝ) (S : Finset (Edge n)) (A : Edge n → G) :
    (∑ E : CCodes s, CW s u E root beta eta S A) =
      Mass s * ∏ i : Fin d, Branch u root beta eta S A (s i) := by
  rw [p4Q2PZ37AXH_child_code_sum]
  unfold p4Q2PZ37AXI_frameMass
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  unfold p4Q2PZ37AXI_branch
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  by_cases h : Incompat root p.1
  · simp only [if_pos h]
    ring
  · simp [h]

theorem p4Q2PZ37AXI_profile_normalized [NeZero n]
    (s : Fin d → ℕ) (u : Finset (Plaquette n → ℕ)) (root : Plaquette n → ℕ)
    (beta eta : ℝ) (S : Finset (Edge n)) (A : Edge n → G) :
    (∑ D : Data (TopG k) r, ∑ _z : Ordered s r D,
      FW r u D root beta eta S A / Mass s) =
      if (∑ i : Fin d, (s i+1)) = k-1 then
        (Nat.factorial (k-1) : ℝ) * ∏ i : Fin d, Branch u root beta eta S A (s i)
      else 0 := by
  have hm := ne_of_gt (p4Q2PZ37AXI_mass_pos s)
  calc
    _ = (∑ D : Data (TopG k) r, ∑ _z : Ordered s r D,
        FW r u D root beta eta S A) / Mass s := by simp only [Finset.sum_div]
    _ = (∑ q : (PV s ≃ NR r) × CCodes s, CW s u q.2 root beta eta S A) / Mass s := by
      rw [p4Q2PZ37AXI_ordered_weight_sum r]
    _ = (Fintype.card (PV s ≃ NR r) : ℝ) *
        (∑ E : CCodes s, CW s u E root beta eta S A) / Mass s := by
      have hs : (∑ q : (PV s ≃ NR r) × CCodes s, CW s u q.2 root beta eta S A) =
          ∑ _e : PV s ≃ NR r, ∑ E : CCodes s, CW s u E root beta eta S A :=
        Fintype.sum_prod_type (fun q : (PV s ≃ NR r) × CCodes s => CW s u q.2 root beta eta S A)
      rw [hs]
      simp
    _ = _ := by
      rw [p4Q2PZ37AXI_coordinate_card r s,p4Q2PZ37AXI_child_factor]
      split
      · field_simp [hm]
      · simp

theorem p4Q2PZ37AXI_rooted_recursion [NeZero n]
    (u : Finset (Plaquette n → ℕ)) (root : Plaquette n → ℕ)
    (beta eta : ℝ) (S : Finset (Edge n)) (A : Edge n → G) :
    RM u r root beta eta S A =
      ∑ j : Fin k, ∑ p : BP k j.val,
        if (∑ i : Fin j.val, (Sizes p i+1)) = k-1 then
          (∏ i : Fin j.val, Branch u root beta eta S A (Sizes p i)) /
            (Nat.factorial j.val : ℝ)
        else 0 := by
  rw [p4Q2PZ37AXE_genuine_component_reindex]
  change (∑ D : Data (TopG k) r, FW r u D root beta eta S A) /
    (Nat.factorial (k-1) : ℝ) = _
  rw [p4Q2PZ37AXI_all_profile_sum r]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro p _
  rw [p4Q2PZ37AXI_profile_normalized r (Sizes p) u root beta eta S A]
  by_cases h : (∑ i : Fin j.val, (Sizes p i+1)) = k-1
  · rw [if_pos h, if_pos h, div_div, mul_comm (Nat.factorial j.val : ℝ)]
    exact mul_div_mul_left _ _ (show (Nat.factorial (k-1) : ℝ) ≠ 0 by positivity)
  · simp [h]

end Genuine
end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXI_Profile
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXI_values
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXI_frameMass
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXI_mass_pos
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXI_nonroot_card
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXI_degree_lt
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXI_component_lt
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXI_actualProfile
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXI_actual_size
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXI_FrameFamily
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXI_profile_unique
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXI_actual_frame_card
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXI_frame_fiber_sum
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXI_fixed_degree_sum
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXI_ordering_card
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXI_forest_normalized
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXI_all_profile_sum
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXI_ordered_weight_sum
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXI_coordinate_card
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXI_branch
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXI_child_factor
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXI_profile_normalized
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXI_rooted_recursion
