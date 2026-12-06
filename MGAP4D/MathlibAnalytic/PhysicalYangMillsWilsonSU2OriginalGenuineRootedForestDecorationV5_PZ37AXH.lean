import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineRootedForestProfileV5_PZ37AXG
import Mathlib.Tactic

/-! Actual rooted forests with ordered components and root-fixed coordinate
frames correspond to AXG decorated forests. Preserve actual vertices,
attachments, genuine AWY codes and AXF component weights. The final sum
over all profiles after forgetting decorations remains a separate goal. -/
namespace MGAP4D.MathlibAnalytic
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 5000

local notation "TopG" => p4Q2PZ37AXE_ambient
local notation "NR" => p4Q2PZ37AXB_Nonroot
local notation "Data" => p4Q2PZ37AXD_Data
local notation "Frame" => p4Q2PZ37AXF_Frame
local notation "PV" => p4Q2PZ37AXG_Vertices
local notation "PF" => p4Q2PZ37AXG_ProfileForest
local notation "CCodes" => p4Q2PZ37AXG_ChildCodes
local notation "Decorated" => p4Q2PZ37AXG_Decorated
local notation "Comp" => p4Q2PZ37AXG_component
local notation "CF" => p4Q2PZ37AXG_componentFrame
local notation "Actual" => p4Q2PZ37AXG_actualData

variable {d k : ℕ} (s : Fin d → ℕ) (r : Fin k)

abbrev p4Q2PZ37AXH_Ordered (D : Data (TopG k) r) :=
  Σ o : Fin d ≃ D.1.1.ConnectedComponent,
    ∀ i : Fin d, Frame (s i) (D.2 (o i)).1
local notation "Ordered" => p4Q2PZ37AXH_Ordered

abbrev p4Q2PZ37AXH_Coordinate (D : Data (TopG k) r) :=
  {e : PV s ≃ NR r //
    (∀ x y : PV s, D.1.1.Reachable (e x) (e y) ↔ x.1 = y.1) ∧
    ∀ i : Fin d, (D.2 (D.1.1.connectedComponentMk (e ⟨i,0⟩))).1.1 = e ⟨i,0⟩}
local notation "Coord" => p4Q2PZ37AXH_Coordinate

def p4Q2PZ37AXH_packCoordinate (D : Data (TopG k) r) (z : Ordered s r D) :
    PV s ≃ NR r := by
  refine Equiv.ofBijective (fun x : PV s => ((z.2 x.1).1 x.2).1) ⟨?_,?_⟩
  · rintro ⟨i,x⟩ ⟨j,y⟩ h
    have hi : D.1.1.connectedComponentMk (((z.2 i).1 x).1) = z.1 i :=
      ((z.2 i).1 x).2
    have hj : D.1.1.connectedComponentMk (((z.2 j).1 y).1) = z.1 j :=
      ((z.2 j).1 y).2
    have hh : (((z.2 i).1 x).1) = (((z.2 j).1 y).1) := h
    have hij := z.1.injective (hi.symm.trans ((congrArg D.1.1.connectedComponentMk hh).trans hj))
    subst j
    have hxy := (z.2 i).1.injective (Subtype.ext hh)
    subst y
    rfl
  · intro v
    obtain ⟨i,hi⟩ := z.1.surjective (D.1.1.connectedComponentMk v)
    obtain ⟨j,hj⟩ := (z.2 i).1.surjective (⟨v,hi.symm⟩ : z.1 i)
    exact ⟨⟨i,j⟩, congrArg Subtype.val hj⟩
local notation "PackCoord" => p4Q2PZ37AXH_packCoordinate

theorem p4Q2PZ37AXH_pack_apply (D : Data (TopG k) r) (z : Ordered s r D)
    (i : Fin d) (j : Fin (s i+1)) :
    PackCoord s r D z ⟨i,j⟩ = ((z.2 i).1 j).1 := by
  rfl

def p4Q2PZ37AXH_unframe (D : Data (TopG k) r) (z : Ordered s r D) :
    Coord s r D := by
  let e := PackCoord s r D z
  refine ⟨e, ?_, ?_⟩
  · intro x y
    have hx : D.1.1.connectedComponentMk (e x) = z.1 x.1 :=
      ((z.2 x.1).1 x.2).2
    have hy : D.1.1.connectedComponentMk (e y) = z.1 y.1 :=
      ((z.2 y.1).1 y.2).2
    constructor
    · intro h
      exact z.1.injective (hx.symm.trans ((SimpleGraph.ConnectedComponent.eq.mpr h).trans hy))
    · intro h
      exact SimpleGraph.ConnectedComponent.eq.mp (hx.trans ((congrArg z.1 h).trans hy.symm))
  · intro i
    have h : D.1.1.connectedComponentMk (e ⟨i,0⟩) = z.1 i :=
      ((z.2 i).1 0).2
    rw [h]
    exact (congrArg Subtype.val (z.2 i).2).symm
local notation "Unframe" => p4Q2PZ37AXH_unframe

def p4Q2PZ37AXH_profile (D : Data (TopG k) r) (q : Coord s r D) :
    PF s q.1 :=
  ⟨D.1.1,D.1.2.1,q.2.1⟩
local notation "Profile" => p4Q2PZ37AXH_profile

def p4Q2PZ37AXH_frames (D : Data (TopG k) r) (q : Coord s r D) :
    Ordered s r D := by
  let F := Profile s r D q
  let o : Fin d ≃ D.1.1.ConnectedComponent := p4Q2PZ37AXG_componentOrder s q.1 F
  refine ⟨o, fun i => ?_⟩
  refine ⟨CF s q.1 F i, ?_⟩
  apply Subtype.ext
  exact (q.2.2 i).symm
local notation "Frames" => p4Q2PZ37AXH_frames

theorem p4Q2PZ37AXH_unframe_frames (D : Data (TopG k) r) (q : Coord s r D) :
    Unframe s r D (Frames s r D q) = q := by
  apply Subtype.ext
  apply Equiv.ext
  rintro ⟨i,j⟩
  rfl

theorem p4Q2PZ37AXH_unframe_injective (D : Data (TopG k) r) :
    Function.Injective (Unframe s r D) := by
  rintro ⟨o,f⟩ ⟨p,g⟩ h
  have he := congrArg Subtype.val h
  have hv (i : Fin d) (j : Fin (s i+1)) :
      ((f i).1 j).1 = ((g i).1 j).1 :=
    congrArg (fun e : PV s ≃ NR r => e ⟨i,j⟩) he
  have hop : o = p := by
    apply Equiv.ext
    intro i
    have h1 : D.1.1.connectedComponentMk (((f i).1 0).1) = o i := ((f i).1 0).2
    have h2 : D.1.1.connectedComponentMk (((g i).1 0).1) = p i := ((g i).1 0).2
    exact h1.symm.trans ((congrArg D.1.1.connectedComponentMk (hv i 0)).trans h2)
  subst p
  have hfg : f = g := by
    funext i
    apply Subtype.ext
    apply Equiv.ext
    intro j
    apply Subtype.ext
    exact hv i j
  subst g
  rfl

def p4Q2PZ37AXH_frameEquiv (D : Data (TopG k) r) :
    Ordered s r D ≃ Coord s r D where
  toFun := Unframe s r D
  invFun := Frames s r D
  left_inv z := p4Q2PZ37AXH_unframe_injective s r D
    (p4Q2PZ37AXH_unframe_frames s r D (Unframe s r D z))
  right_inv := p4Q2PZ37AXH_unframe_frames s r D

theorem p4Q2PZ37AXH_actual_of_coordinate (D : Data (TopG k) r) (q : Coord s r D) :
    Actual s r q.1 (Profile s r D q) = D := by
  rcases D with ⟨F,a⟩
  let P := Profile s r ⟨F,a⟩ q
  let R := Actual s r q.1 P
  have hF : R.1 = F := Subtype.ext rfl
  have ha : R.2 = a := by
    funext c
    apply Subtype.ext
    apply Subtype.ext
    obtain ⟨i,hi⟩ := (p4Q2PZ37AXG_componentOrder s q.1 P).surjective c
    change Comp s q.1 P i = c at hi
    subst c
    exact (p4Q2PZ37AXG_actualData_root s r q.1 P i).trans (q.2.2 i).symm
  exact Sigma.ext hF (heq_of_eq ha)

theorem p4Q2PZ37AXH_coordinate_heq {D E : Data (TopG k) r}
    (h : D = E) {x : Coord s r D} {y : Coord s r E} (he : x.1 = y.1) :
    HEq x y := by
  subst E
  exact heq_of_eq (Subtype.ext he)

abbrev p4Q2PZ37AXH_AllCoordinates := Σ D : Data (TopG k) r, Coord s r D
local notation "AllCoord" => p4Q2PZ37AXH_AllCoordinates

abbrev p4Q2PZ37AXH_AllOrdered := Σ D : Data (TopG k) r, Ordered s r D
local notation "AllOrd" => p4Q2PZ37AXH_AllOrdered

def p4Q2PZ37AXH_toDecorated (z : AllCoord s r) : Decorated s (NR r) :=
  ⟨z.2.1,Profile s r z.1 z.2⟩
local notation "ToDec" => p4Q2PZ37AXH_toDecorated

def p4Q2PZ37AXH_fromDecorated (z : Decorated s (NR r)) : AllCoord s r :=
  ⟨Actual s r z.1 z.2,
    ⟨z.1,z.2.2.2,fun i => p4Q2PZ37AXG_actualData_root s r z.1 z.2 i⟩⟩
local notation "FromDec" => p4Q2PZ37AXH_fromDecorated

theorem p4Q2PZ37AXH_to_from (z : Decorated s (NR r)) :
    ToDec s r (FromDec s r z) = z := by
  rcases z with ⟨e,F⟩
  apply Sigma.ext rfl
  apply heq_of_eq
  apply Subtype.ext
  rfl

theorem p4Q2PZ37AXH_to_injective :
    Function.Injective (ToDec s r) := by
  rintro ⟨D,x⟩ ⟨E,y⟩ h
  have he : x.1 = y.1 := congrArg Sigma.fst h
  have hd := congrArg (fun z : Decorated s (NR r) => Actual s r z.1 z.2) h
  change Actual s r x.1 (Profile s r D x) = Actual s r y.1 (Profile s r E y) at hd
  have hDE := (p4Q2PZ37AXH_actual_of_coordinate s r D x).symm.trans
    (hd.trans (p4Q2PZ37AXH_actual_of_coordinate s r E y))
  exact Sigma.ext hDE (p4Q2PZ37AXH_coordinate_heq s r hDE he)

def p4Q2PZ37AXH_coordinateEquiv : AllCoord s r ≃ Decorated s (NR r) where
  toFun := ToDec s r
  invFun := FromDec s r
  left_inv z := p4Q2PZ37AXH_to_injective s r (p4Q2PZ37AXH_to_from s r (ToDec s r z))
  right_inv := p4Q2PZ37AXH_to_from s r

def p4Q2PZ37AXH_allFrameEquiv : AllOrd s r ≃ AllCoord s r where
  toFun z := ⟨z.1,Unframe s r z.1 z.2⟩
  invFun z := ⟨z.1,Frames s r z.1 z.2⟩
  left_inv := by
    rintro ⟨D,z⟩
    exact congrArg (fun x : Ordered s r D => (⟨D,x⟩ : AllOrd s r))
      ((p4Q2PZ37AXH_frameEquiv s r D).symm_apply_apply z)
  right_inv := by
    rintro ⟨D,z⟩
    exact congrArg (fun x : Coord s r D => (⟨D,x⟩ : AllCoord s r))
      (p4Q2PZ37AXH_unframe_frames s r D z)

def p4Q2PZ37AXH_orderedCodeEquiv : AllOrd s r ≃ ((PV s ≃ NR r) × CCodes s) :=
  (p4Q2PZ37AXH_allFrameEquiv s r).trans
    ((p4Q2PZ37AXH_coordinateEquiv s r).trans (p4Q2PZ37AXG_decoratedEquiv s))

local instance (F : SimpleGraph (NR r)) : Fintype F.ConnectedComponent := Fintype.ofFinite _
local instance (F : SimpleGraph (NR r)) (c : F.ConnectedComponent) : Fintype c := Fintype.ofFinite _

theorem p4Q2PZ37AXH_frame_family_card (D : Data (TopG k) r)
    (o : Fin d ≃ D.1.1.ConnectedComponent) (h : ∀ i, Fintype.card (o i) = s i+1) :
    Fintype.card (∀ i : Fin d, Frame (s i) (D.2 (o i)).1) =
      ∏ i : Fin d, Nat.factorial (s i) := by
  rw [Fintype.card_pi]
  apply Finset.prod_congr rfl
  intro i _
  have hc := p4Q2PZ37AXF_frame_card (D.2 (o i)).1 (h i)
  have bridge (a b : Fintype (Frame (s i) (D.2 (o i)).1)) :
      @Fintype.card _ a = @Fintype.card _ b :=
    @Fintype.card_congr _ _ a b (Equiv.refl _)
  exact (bridge _ _).trans hc

section Genuine
local notation "Plaquette" => PeriodicHypercubicPlaquette
local notation "Edge" => PeriodicHypercubicEdge
local notation "G" => Matrix.specialUnitaryGroup (Fin 2) ℂ
local notation "L" => p4Q2PZ37AXE_Label
local notation "Std" => p4Q2PZ37AXF_standard
local notation "Code" => p4Q2PZ37AXD_Code
local notation "Weight" => p4Q2PZ37AWW_weight
local notation "Incompat" => p4Q2PZ37AWW_incompatible
local notation "RM" => p4Q2PZ37AXE_rootedMajorant
local notation "Forget" => p4Q2PZ37AXD_forget
variable {n : ℕ}

local instance {j : ℕ} : Fintype (Code (TopG j)) := Fintype.ofFinite _
local instance : Fintype (Decorated s (NR r)) := Fintype.ofFinite _

def p4Q2PZ37AXH_forestWeight [NeZero n]
    (u : Finset (Plaquette n → ℕ)) (D : Data (TopG k) r)
    (root : Plaquette n → ℕ) (beta eta : ℝ) (S : Finset (Edge n)) (A : Edge n → G) : ℝ :=
  ∏ c : D.1.1.ConnectedComponent, ∑ l : c → L u,
    p4Q2PZ37AXE_childFactor D.1.1 (Forget (TopG k) r D.1 D.2) root beta eta S A c l
local notation "FW" => p4Q2PZ37AXH_forestWeight

def p4Q2PZ37AXH_codeWeight [NeZero n]
    (u : Finset (Plaquette n → ℕ)) (E : CCodes s)
    (root : Plaquette n → ℕ) (beta eta : ℝ) (S : Finset (Edge n)) (A : Edge n → G) : ℝ :=
  ∏ i : Fin d, ∑ l : Fin (s i+1) → L u, Std (E i) root beta eta S A l
local notation "CW" => p4Q2PZ37AXH_codeWeight

theorem p4Q2PZ37AXH_weight_transport [NeZero n]
    (u : Finset (Plaquette n → ℕ)) (e : PV s ≃ NR r) (F : PF s e)
    (root : Plaquette n → ℕ) (beta eta : ℝ) (S : Finset (Edge n)) (A : Edge n → G) :
    FW r u (Actual s r e F) root beta eta S A =
      CW s u (p4Q2PZ37AXG_extract s e F) root beta eta S A := by
  let D := Actual s r e F
  let o : Fin d ≃ D.1.1.ConnectedComponent := p4Q2PZ37AXG_componentOrder s e F
  let K (c : D.1.1.ConnectedComponent) := ∑ l : c → L u,
    p4Q2PZ37AXE_childFactor D.1.1 (Forget (TopG k) r D.1 D.2) root beta eta S A c l
  change (∏ c, K c) = _
  calc
    _ = ∏ i, K (o i) := (o.prod_comp K).symm
    _ = _ := by
      apply Finset.prod_congr rfl
      intro i _
      let fr : Frame (s i) ((D.2 (o i)).1) := ⟨CF s e F i, by
        apply Subtype.ext
        exact (p4Q2PZ37AXG_actualData_root s r e F i).symm⟩
      exact p4Q2PZ37AXF_component_label_transport u D.1 (Forget (TopG k) r D.1 D.2)
        (o i) fr root beta eta S A

theorem p4Q2PZ37AXH_decorated_weight_sum [NeZero n]
    (u : Finset (Plaquette n → ℕ)) (root : Plaquette n → ℕ)
    (beta eta : ℝ) (S : Finset (Edge n)) (A : Edge n → G) :
    (∑ z : Decorated s (NR r), FW r u (Actual s r z.1 z.2) root beta eta S A) =
      ∑ q : (PV s ≃ NR r) × CCodes s, CW s u q.2 root beta eta S A := by
  let eqv : Decorated s (NR r) ≃ ((PV s ≃ NR r) × CCodes s) := p4Q2PZ37AXG_decoratedEquiv s
  calc
    _ = ∑ z : Decorated s (NR r), CW s u (eqv z).2 root beta eta S A :=
      Finset.sum_congr rfl (fun z _ => p4Q2PZ37AXH_weight_transport s r u z.1 z.2 root beta eta S A)
    _ = _ := eqv.sum_comp (fun q => CW s u q.2 root beta eta S A)

theorem p4Q2PZ37AXH_child_code_sum [NeZero n]
    (u : Finset (Plaquette n → ℕ)) (root : Plaquette n → ℕ)
    (beta eta : ℝ) (S : Finset (Edge n)) (A : Edge n → G) :
    (∑ E : CCodes s, CW s u E root beta eta S A) =
      ∏ i : Fin d, ∑ p : L u, if Incompat root p.1 then
        Weight beta eta p.1 S A * ((Nat.factorial (s i) : ℝ) *
          RM u (0 : Fin (s i+1)) p.1 beta eta S A) else 0 := by
  unfold p4Q2PZ37AXH_codeWeight
  calc
    _ = ∏ i : Fin d, ∑ E : Code (TopG (s i+1)), ∑ l : Fin (s i+1) → L u,
        Std E root beta eta S A l :=
      (Fintype.prod_sum (fun i (E : Code (TopG (s i+1))) =>
        ∑ l : Fin (s i+1) → L u, Std E root beta eta S A l)).symm
    _ = _ := Finset.prod_congr rfl (fun i _ => p4Q2PZ37AXF_standard_total (s := s i) u root beta eta S A)

end Genuine
end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXH_Ordered
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXH_Coordinate
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXH_packCoordinate
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXH_pack_apply
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXH_unframe
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXH_profile
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXH_frames
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXH_unframe_frames
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXH_unframe_injective
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXH_frameEquiv
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXH_actual_of_coordinate
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXH_coordinate_heq
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXH_AllCoordinates
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXH_AllOrdered
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXH_toDecorated
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXH_fromDecorated
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXH_to_from
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXH_to_injective
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXH_coordinateEquiv
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXH_allFrameEquiv
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXH_orderedCodeEquiv
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXH_frame_family_card
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXH_forestWeight
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXH_codeWeight
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXH_weight_transport
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXH_decorated_weight_sum
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXH_child_code_sum
