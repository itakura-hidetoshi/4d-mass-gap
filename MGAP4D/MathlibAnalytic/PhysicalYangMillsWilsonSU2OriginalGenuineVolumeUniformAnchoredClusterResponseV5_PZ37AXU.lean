import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineLocalBoundaryResponseDecayV5_PZ37AXT
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic

/-! Localized absolute cluster bounds on the actual finite Wilson lattice.
Keep a mark when moving a touching label to zero; the inverse swap preserves
the labelled cluster, including repeated profiles. The marked finite sum is
bounded by the full root-label fibre, exactly cancelling the (m+1) factor
in AXL. The remaining rooted bound uses AXK and the AWW plaquette-local
activity estimate. No continuum or Gibbs covariance claim is made. -/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory Filter
open scoped Classical BigOperators Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option synthInstance.maxHeartbeats 600000
set_option maxRecDepth 6000

local notation "G" => Matrix.specialUnitaryGroup (Fin 2) ℂ
local notation "Haar" => normalizedCompactHaar G
local notation "Edge" => PeriodicHypercubicEdge
local notation "Plaquette" => PeriodicHypercubicPlaquette
local notation "P" => p4Q2PZ37AXK_Polymer
local notation "RI" => p4Q2PZ37AXL_RootIndex
local notation "FI" => p4Q2PZ37AXL_FullIndex
local notation "Supp" => p4Q2PZ37AWN_support
local notation "Poly" => p4Q2PZ37AWQ_isPolymer
local notation "Edges" => p4Q2PZ37AWN_edgeSupport
local notation "BM" => p4Q2PZ37AWK_boundaryMultiplicity
local notation "Weight" => p4Q2PZ37AWW_weight
local notation "Scale" => p4Q2PZ37AWW_scale
local notation "Cluster" => p4Q2PZ37AXK_clusterTerm
local notation "Full" => p4Q2PZ37AXL_fullTerm
local notation "Root" => p4Q2PZ37AXL_rootTerm
local notation "Threshold" => p4Q2PZ37AWX_threshold
local notation "OE" => p4Q2PZ37AWY_orderedEdges
local notation "EG" => p4Q2PZ37AWY_edgeGraph
local notation "CE" => p4Q2PZ37AWY_connectedEdges
local notation "Ursell" => p4Q2PZ37AWY_ursell

local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2
local instance : IsProbabilityMeasure Haar := normalizedCompactHaar_isProbabilityMeasure G
attribute [local instance] p4Q2PZ37AWH_link_probability p4Q2PZ37AWH_measure_probability

section Relabel
variable {k : ℕ}
local notation "V" => Fin k
local notation "EP" => V × V

def p4Q2PZ37AXU_reedge (s : Equiv.Perm V) (a : EP) : EP :=
  if s a.1 < s a.2 then (s a.1,s a.2) else (s a.2,s a.1)
local notation "RE" => p4Q2PZ37AXU_reedge

theorem p4Q2PZ37AXU_reedge_or (s : Equiv.Perm V) (a : EP) :
    RE s a = (s a.1,s a.2) ∨ RE s a = (s a.2,s a.1) := by
  unfold p4Q2PZ37AXU_reedge
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem p4Q2PZ37AXU_reedge_ordered (s : Equiv.Perm V) (a : EP)
    (ha : a.1 < a.2) : (RE s a).1 < (RE s a).2 := by
  have hn : s a.1 ≠ s a.2 := fun h => (ne_of_lt ha) (s.injective h)
  unfold p4Q2PZ37AXU_reedge
  split
  · assumption
  · exact lt_of_le_of_ne (le_of_not_gt (by assumption)) hn.symm

theorem p4Q2PZ37AXU_reedge_inverse (s : Equiv.Perm V) (a : EP)
    (ha : a.1 < a.2) : RE s.symm (RE s a) = a := by
  rcases a with ⟨i,j⟩
  change i < j at ha
  unfold p4Q2PZ37AXU_reedge
  split
  · simp [ha]
  · simp [not_lt_of_gt ha]

def p4Q2PZ37AXU_moveEdges (s : Equiv.Perm V) (E : Finset EP) : Finset EP :=
  E.image (RE s)
local notation "ME" => p4Q2PZ37AXU_moveEdges

theorem p4Q2PZ37AXU_image_pair (s : Equiv.Perm V) (E : Finset EP) (i j : V)
    (h : (s i,s j) ∈ ME s E) : (i,j) ∈ E ∨ (j,i) ∈ E := by
  obtain ⟨⟨a,b⟩,hab,he⟩ := Finset.mem_image.mp h
  rcases p4Q2PZ37AXU_reedge_or s (a,b) with h1 | h2
  · rw [h1] at he
    obtain ⟨ha,hb⟩ := Prod.mk.inj he
    have hai := s.injective ha
    have hbj := s.injective hb
    change a = i at hai
    change b = j at hbj
    subst a
    subst b
    exact Or.inl hab
  · rw [h2] at he
    obtain ⟨hb,ha⟩ := Prod.mk.inj he
    have haj := s.injective ha
    have hbi := s.injective hb
    change a = j at haj
    change b = i at hbi
    subst a
    subst b
    exact Or.inr hab

theorem p4Q2PZ37AXU_pair_image (s : Equiv.Perm V) (E : Finset EP) (i j : V)
    (h : (i,j) ∈ E) : (s i,s j) ∈ ME s E ∨ (s j,s i) ∈ ME s E := by
  have hh : RE s (i,j) ∈ ME s E := Finset.mem_image_of_mem _ h
  rcases p4Q2PZ37AXU_reedge_or s (i,j) with h1 | h2
  · exact Or.inl (h1 ▸ hh)
  · exact Or.inr (h2 ▸ hh)

theorem p4Q2PZ37AXU_move_adj (s : Equiv.Perm V) (E : Finset EP) (i j : V) :
    (EG (ME s E)).Adj (s i) (s j) ↔ (EG E).Adj i j := by
  change (s i ≠ s j ∧ ((s i,s j) ∈ ME s E ∨ (s j,s i) ∈ ME s E)) ↔
    (i ≠ j ∧ ((i,j) ∈ E ∨ (j,i) ∈ E))
  constructor
  · rintro ⟨hn,h|h⟩
    · exact ⟨fun he => hn (congrArg s he),p4Q2PZ37AXU_image_pair s E i j h⟩
    · exact ⟨fun he => hn (congrArg s he),(p4Q2PZ37AXU_image_pair s E j i h).symm⟩
  · rintro ⟨hn,h|h⟩
    · exact ⟨fun he => hn (s.injective he),p4Q2PZ37AXU_pair_image s E i j h⟩
    · exact ⟨fun he => hn (s.injective he),(p4Q2PZ37AXU_pair_image s E j i h).symm⟩

def p4Q2PZ37AXU_moveIso (s : Equiv.Perm V) (E : Finset EP) :
    EG E ≃g EG (ME s E) where
  toEquiv := s
  map_rel_iff' := p4Q2PZ37AXU_move_adj s E _ _

theorem p4Q2PZ37AXU_move_inverse (s : Equiv.Perm V) (E : Finset EP)
    (hE : ∀ a ∈ E, a.1 < a.2) : ME s.symm (ME s E) = E := by
  ext a
  constructor
  · intro ha
    obtain ⟨b,hb,hba⟩ := Finset.mem_image.mp ha
    obtain ⟨c,hc,hcb⟩ := Finset.mem_image.mp hb
    rw [← hcb,p4Q2PZ37AXU_reedge_inverse s c (hE c hc)] at hba
    exact hba ▸ hc
  · intro ha
    exact Finset.mem_image.mpr ⟨RE s a,Finset.mem_image_of_mem _ ha,
      p4Q2PZ37AXU_reedge_inverse s a (hE a ha)⟩

theorem p4Q2PZ37AXU_move_card (s : Equiv.Perm V) (E : Finset EP)
    (hE : ∀ a ∈ E, a.1 < a.2) : (ME s E).card = E.card := by
  apply Finset.card_image_of_injOn
  intro a ha b hb h
  have hh := congrArg (RE s.symm) h
  rw [p4Q2PZ37AXU_reedge_inverse s a (hE a ha),
    p4Q2PZ37AXU_reedge_inverse s b (hE b hb)] at hh
  exact hh

theorem p4Q2PZ37AXU_connected_ordered (H : SimpleGraph V) (E : Finset EP)
    (hE : E ∈ CE H) : ∀ a ∈ E, a.1 < a.2 := by
  have hs : E ⊆ OE H := Finset.mem_powerset.mp (Finset.mem_filter.mp hE).1
  intro a ha
  exact ((p4Q2PZ37AWY_ordered_mem H a).1 (hs ha)).1

theorem p4Q2PZ37AXU_move_connected (H K : SimpleGraph V) (s : Equiv.Perm V)
    (hs : ∀ i j : V, K.Adj (s i) (s j) ↔ H.Adj i j)
    (E : Finset EP) (hE : E ∈ CE H) : ME s E ∈ CE K := by
  obtain ⟨hsub,hconn⟩ := Finset.mem_filter.mp hE
  have hsub' := Finset.mem_powerset.mp hsub
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_powerset.mpr ?_,(p4Q2PZ37AXU_moveIso s E).connected_iff.mp hconn⟩
  intro a ha
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨hlt,hadj⟩ := (p4Q2PZ37AWY_ordered_mem H b).1 (hsub' hb)
  apply (p4Q2PZ37AWY_ordered_mem K (RE s b)).2
  refine ⟨p4Q2PZ37AXU_reedge_ordered s b hlt,?_⟩
  rcases p4Q2PZ37AXU_reedge_or s b with h|h
  · rw [h]
    exact (hs _ _).2 hadj
  · rw [h]
    exact ((hs _ _).2 hadj).symm

theorem p4Q2PZ37AXU_ursell_relabel (H K : SimpleGraph V) (s : Equiv.Perm V)
    (hs : ∀ i j : V, K.Adj (s i) (s j) ↔ H.Adj i j) :
    Ursell H = Ursell K := by
  have ht : ∀ i j : V, H.Adj (s.symm i) (s.symm j) ↔ K.Adj i j := by
    intro i j
    simpa only [Equiv.apply_symm_apply] using (hs (s.symm i) (s.symm j)).symm
  unfold p4Q2PZ37AWY_ursell
  refine Finset.sum_bij' (fun E _ => ME s E) (fun E _ => ME s.symm E) ?_ ?_ ?_ ?_ ?_
  · exact p4Q2PZ37AXU_move_connected H K s hs
  · exact p4Q2PZ37AXU_move_connected K H s.symm ht
  · intro E hE
    exact p4Q2PZ37AXU_move_inverse s E (p4Q2PZ37AXU_connected_ordered H E hE)
  · intro E hE
    exact p4Q2PZ37AXU_move_inverse s.symm E (p4Q2PZ37AXU_connected_ordered K E hE)
  · intro E hE
    rw [p4Q2PZ37AXU_move_card s E (p4Q2PZ37AXU_connected_ordered H E hE)]

end Relabel

section Anchor
variable {n : ℕ} [NeZero n]

theorem p4Q2PZ37AXU_coefficient_relabel {k : ℕ}
    (f : Fin k → Plaquette n → ℕ) (s : Equiv.Perm (Fin k)) :
    p4Q2PZ37AWY_clusterCoefficient (fun i => f (s i)) = p4Q2PZ37AWY_clusterCoefficient f := by
  apply p4Q2PZ37AXU_ursell_relabel _ _ s
  intro i j
  simp only [p4Q2PZ37AWY_graph_adj]
  exact and_congr (not_congr s.injective.eq_iff) Iff.rfl

def p4Q2PZ37AXU_anchorFaces (D : Finset (Edge n)) : Finset (Plaquette n) :=
  Finset.univ.filter (fun p => ∃ e ∈ D, 0 < BM p e)
local notation "QFaces" => p4Q2PZ37AXU_anchorFaces

def p4Q2PZ37AXU_touch (Q : Finset (Plaquette n)) (p : P n) : Prop :=
  ∃ v ∈ Supp p.1, v ∈ Q
local notation "Touch" => p4Q2PZ37AXU_touch

def p4Q2PZ37AXU_hit (Q : Finset (Plaquette n)) (y : FI n) : Prop :=
  ∃ i : Fin (y.1+1), Touch Q (y.2 i)
local notation "Hit" => p4Q2PZ37AXU_hit

theorem p4Q2PZ37AXU_no_hit_disjoint (D : Finset (Edge n)) (y : FI n)
    (h : ¬ Hit (QFaces D) y) : Disjoint (p4Q2PZ37AXT_edges y) D := by
  apply Finset.disjoint_left.mpr
  intro e he hd
  obtain ⟨p,hp,hpe⟩ := (Finset.mem_filter.mp he).2
  obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hp
  exact h ⟨i,p,hi,Finset.mem_filter.mpr ⟨Finset.mem_univ _,e,hd,hpe⟩⟩

abbrev p4Q2PZ37AXU_Marked (n : ℕ) [NeZero n] := Σ y : FI n, Fin (y.1+1)
local notation "MI" => p4Q2PZ37AXU_Marked

def p4Q2PZ37AXU_markSwap (a : MI n) : MI n :=
  ⟨⟨a.1.1,fun j => a.1.2 (Equiv.swap 0 a.2 j)⟩,a.2⟩
local notation "MS" => p4Q2PZ37AXU_markSwap

theorem p4Q2PZ37AXU_markSwap_involutive : Function.Involutive (MS : MI n → MI n) := by
  rintro ⟨⟨m,f⟩,i⟩
  change (⟨⟨m,fun j => f (Equiv.swap 0 i (Equiv.swap 0 i j))⟩,i⟩ : MI n) = ⟨⟨m,f⟩,i⟩
  simp

theorem p4Q2PZ37AXU_swap_root (a : MI n) : (MS a).1.2 0 = a.1.2 a.2 := by
  change a.1.2 (Equiv.swap 0 a.2 0) = _
  rw [Equiv.swap_apply_left]

theorem p4Q2PZ37AXU_full_swap (beta eta : ℝ) (S : Finset (Edge n)) (A : Edge n → G)
    (a : MI n) : Full beta eta S A (MS a).1 = Full beta eta S A a.1 := by
  rcases a with ⟨⟨m,f⟩,i⟩
  let s : Equiv.Perm (Fin (m+1)) := Equiv.swap 0 i
  have hc := p4Q2PZ37AXU_coefficient_relabel (fun v => (f v).1) s
  have hp : (∏ v : Fin (m+1), p4Q2PZ37AXK_signedActivity beta eta S A (f (s v)).1) =
      ∏ v : Fin (m+1), p4Q2PZ37AXK_signedActivity beta eta S A (f v).1 :=
    s.bijective.prod_comp (fun v => p4Q2PZ37AXK_signedActivity beta eta S A (f v).1)
  change p4Q2PZ37AWY_clusterCoefficient (fun v => (f (s v)).1) *
    (∏ v : Fin (m+1), p4Q2PZ37AXK_signedActivity beta eta S A (f (s v)).1) /
    (Nat.factorial (m+1) : ℝ) = _
  unfold p4Q2PZ37AXL_fullTerm
  rw [hc,hp]

def p4Q2PZ37AXU_choose (Q : Finset (Plaquette n)) (y : FI n) : Fin (y.1+1) :=
  if h : Hit Q y then Classical.choose h else 0
local notation "Choose" => p4Q2PZ37AXU_choose

theorem p4Q2PZ37AXU_choose_touch (Q : Finset (Plaquette n)) (y : FI n)
    (h : Hit Q y) : Touch Q (y.2 (Choose Q y)) := by
  unfold p4Q2PZ37AXU_choose
  rw [dif_pos h]
  exact Classical.choose_spec h

def p4Q2PZ37AXU_code (Q : Finset (Plaquette n)) (y : FI n) : MI n :=
  MS ⟨y,Choose Q y⟩
local notation "Code" => p4Q2PZ37AXU_code

theorem p4Q2PZ37AXU_code_injective (Q : Finset (Plaquette n)) :
    Function.Injective (Code Q) := by
  intro y z h
  have hi : Function.Involutive (MS : MI n → MI n) := p4Q2PZ37AXU_markSwap_involutive
  have h' := hi.injective h
  exact congrArg Sigma.fst h'

theorem p4Q2PZ37AXU_code_root (Q : Finset (Plaquette n)) (y : FI n)
    (h : Hit Q y) : Touch Q ((Code Q y).1.2 0) := by
  unfold p4Q2PZ37AXU_code
  rw [p4Q2PZ37AXU_swap_root]
  exact p4Q2PZ37AXU_choose_touch Q y h

theorem p4Q2PZ37AXU_code_full (beta eta : ℝ) (S : Finset (Edge n)) (A : Edge n → G)
    (Q : Finset (Plaquette n)) (y : FI n) :
    Full beta eta S A (Code Q y).1 = Full beta eta S A y :=
  p4Q2PZ37AXU_full_swap beta eta S A ⟨y,Choose Q y⟩

theorem p4Q2PZ37AXU_root_factor (beta eta : ℝ) (S : Finset (Edge n))
    (A : Edge n → G) (q : RI n) :
    ((q.2.1+1 : ℕ) : ℝ) * |Full beta eta S A (p4Q2PZ37AXL_fullEquiv n q)| =
      Weight beta eta q.1.1 S A * |Cluster beta eta S A q.1.1 q.2| := by
  rw [p4Q2PZ37AXL_full_transport]
  unfold p4Q2PZ37AXL_rootTerm
  rw [abs_div,abs_mul,p4Q2PZ37AXK_abs_activity,
    abs_of_nonneg (show 0 ≤ ((q.2.1+1 : ℕ) : ℝ) by positivity)]
  have hd : ((q.2.1+1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hd]

theorem p4Q2PZ37AXU_polymer_bound (beta theta : ℝ) (S : Finset (Edge n))
    (A : Edge n → G) (Q : Finset (Plaquette n)) (h : 400 * Scale beta theta < 1)
    (u : Finset (P n)) (hu : ∀ p ∈ u, Touch Q p) :
    (∑ p ∈ u, Weight beta theta p.1 S A) ≤
      (Q.card : ℝ) * (Scale beta theta / (1 - 400 * Scale beta theta)) := by
  let w := fun p : P n => Weight beta theta p.1 S A
  let b := Scale beta theta / (1 - 400 * Scale beta theta)
  calc
    _ ≤ ∑ p ∈ u, ∑ v ∈ Q, if v ∈ Supp p.1 then w p else 0 := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨v,hv,hq⟩ := hu p hp
      have hn : ∀ x : Plaquette n, 0 ≤ (if x ∈ Supp p.1 then w p else 0) := by
        intro x
        split
        · exact p4Q2PZ37AWW_weight_nonneg beta theta p.1 S A
        · exact le_refl 0
      calc
        w p = (if v ∈ Supp p.1 then w p else 0) := (if_pos hv).symm
        _ ≤ _ := Finset.single_le_sum (fun x _ => hn x) hq
    _ = ∑ v ∈ Q, ∑ p ∈ u.filter (fun p => v ∈ Supp p.1), w p := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_filter]
    _ ≤ ∑ _v ∈ Q, b := by
      apply Finset.sum_le_sum
      intro v _
      let t := u.filter (fun p => v ∈ Supp p.1)
      have ht : (∑ p ∈ t, w p) = ∑ p ∈ t.image Subtype.val, Weight beta theta p S A := by
        symm
        exact Finset.sum_image (fun _ _ _ _ hh => Subtype.ext hh)
      change (∑ p ∈ t, w p) ≤ b
      rw [ht]
      apply p4Q2PZ37AWW_rooted_finite_bound beta theta v h _ _ S A
      intro p hp
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
      exact ⟨q.2,(Finset.mem_filter.mp hq).2⟩
    _ = _ := by simp [b]

theorem p4Q2PZ37AXU_rooted_finite_bound (beta eta alpha : ℝ) (ha : 0 < alpha)
    (hb : |beta| ≤ Threshold (alpha+eta) alpha) (S : Finset (Edge n)) (A : Edge n → G)
    (Q : Finset (Plaquette n)) (F : Finset (RI n)) (hF : ∀ q ∈ F, Touch Q q.1) :
    (∑ q ∈ F, Weight beta eta q.1.1 S A * |Cluster beta eta S A q.1.1 q.2|) ≤
      (Q.card : ℝ) * (alpha/21) := by
  let u := F.image Prod.fst
  let t := F.image Prod.snd
  have hsub : F ⊆ u.product t := by
    intro q hq
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem Prod.fst hq,
      Finset.mem_image_of_mem Prod.snd hq⟩
  have hu : ∀ p ∈ u, Touch Q p := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    exact hF q hq
  let w := fun p : P n => Weight beta eta p.1 S A
  let c := fun p : P n => Real.exp (alpha * ((Supp p.1).card : ℝ))
  obtain ⟨hs,hc⟩ := p4Q2PZ37AWX_numerical_criterion beta (alpha+eta) alpha ha hb
  calc
    _ ≤ ∑ q ∈ u.product t, w q.1 * |Cluster beta eta S A q.1.1 q.2| := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro q _ _
      exact mul_nonneg (p4Q2PZ37AWW_weight_nonneg beta eta q.1.1 S A) (abs_nonneg _)
    _ = ∑ p ∈ u, w p * (∑ x ∈ t, |Cluster beta eta S A p.1 x|) := by
      calc
        _ = ∑ p ∈ u, ∑ x ∈ t, w p * |Cluster beta eta S A p.1 x| :=
          Finset.sum_product u t (fun q : RI n => w q.1 * |Cluster beta eta S A q.1.1 q.2|)
        _ = _ := by simp only [Finset.mul_sum]
    _ ≤ ∑ p ∈ u, w p * c p := by
      apply Finset.sum_le_sum
      intro p _
      exact mul_le_mul_of_nonneg_left
        (p4Q2PZ37AXK_cluster_finite_bound beta eta S A alpha ha hb p.1 t)
        (p4Q2PZ37AWW_weight_nonneg beta eta p.1 S A)
    _ = ∑ p ∈ u, Weight beta (alpha+eta) p.1 S A := by
      apply Finset.sum_congr rfl
      intro p _
      exact p4Q2PZ37AXA_weight_split beta alpha eta p.1 S A
    _ ≤ (Q.card : ℝ) * (Scale beta (alpha+eta) / (1 - 400 * Scale beta (alpha+eta))) :=
      p4Q2PZ37AXU_polymer_bound beta (alpha+eta) S A Q hs u hu
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hc]) (by positivity)

def p4Q2PZ37AXU_anchoredAbs (beta eta : ℝ) (S : Finset (Edge n))
    (A : Edge n → G) (Q : Finset (Plaquette n)) (y : FI n) : ℝ :=
  if Hit Q y then |Full beta eta S A y| else 0
local notation "AA" => p4Q2PZ37AXU_anchoredAbs

theorem p4Q2PZ37AXU_anchored_nonneg (beta eta : ℝ) (S : Finset (Edge n))
    (A : Edge n → G) (Q : Finset (Plaquette n)) (y : FI n) :
    0 ≤ AA beta eta S A Q y := by
  unfold p4Q2PZ37AXU_anchoredAbs
  split
  · exact abs_nonneg _
  · exact le_refl _

theorem p4Q2PZ37AXU_anchored_finite_bound (beta eta alpha : ℝ) (ha : 0 < alpha)
    (hb : |beta| ≤ Threshold (alpha+eta) alpha) (S : Finset (Edge n)) (A : Edge n → G)
    (Q : Finset (Plaquette n)) (F : Finset (FI n)) :
    (∑ y ∈ F, AA beta eta S A Q y) ≤ (Q.card : ℝ) * (alpha/21) := by
  let u := F.filter (Hit Q)
  let m := u.image (Code Q)
  let z := m.image (fun a : MI n => a.1)
  let t := z.sigma (fun y => (Finset.univ : Finset (Fin (y.1+1))))
  let R := z.image (p4Q2PZ37AXL_fullEquiv n).symm
  have hm : m ⊆ t := by
    intro a ha
    exact Finset.mem_sigma.mpr ⟨Finset.mem_image_of_mem _ ha,Finset.mem_univ _⟩
  have hz : ∀ y ∈ z, Touch Q (y.2 0) := by
    intro y hy
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    exact p4Q2PZ37AXU_code_root Q x (Finset.mem_filter.mp hx).2
  have hR : ∀ q ∈ R, Touch Q q.1 := by
    intro q hq
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hq
    exact hz y hy
  calc
    _ = ∑ y ∈ u, |Full beta eta S A y| := by
      simp only [u,Finset.sum_filter,p4Q2PZ37AXU_anchoredAbs]
    _ = ∑ a ∈ m, |Full beta eta S A a.1| := by
      symm
      rw [show m = u.image (Code Q) from rfl,Finset.sum_image
        (fun _ _ _ _ h => p4Q2PZ37AXU_code_injective Q h)]
      apply Finset.sum_congr rfl
      intro y _
      rw [p4Q2PZ37AXU_code_full]
    _ ≤ ∑ a ∈ t, |Full beta eta S A a.1| :=
      Finset.sum_le_sum_of_subset_of_nonneg hm (fun a _ _ => abs_nonneg (Full beta eta S A a.1))
    _ = ∑ y ∈ z, ((y.1+1 : ℕ) : ℝ) * |Full beta eta S A y| := by
      rw [show t = z.sigma (fun y => (Finset.univ : Finset (Fin (y.1+1)))) from rfl,Finset.sum_sigma]
      simp
    _ = ∑ q ∈ R, Weight beta eta q.1.1 S A * |Cluster beta eta S A q.1.1 q.2| := by
      symm
      rw [show R = z.image (p4Q2PZ37AXL_fullEquiv n).symm from rfl,
        Finset.sum_image (fun _ _ _ _ h => (p4Q2PZ37AXL_fullEquiv n).symm.injective h)]
      apply Finset.sum_congr rfl
      intro y _
      have hq := p4Q2PZ37AXU_root_factor beta eta S A ((p4Q2PZ37AXL_fullEquiv n).symm y)
      simpa only [Equiv.apply_symm_apply] using hq.symm
    _ ≤ _ := p4Q2PZ37AXU_rooted_finite_bound beta eta alpha ha hb S A Q R hR

theorem p4Q2PZ37AXU_anchored_summable (beta eta alpha : ℝ) (ha : 0 < alpha)
    (hb : |beta| ≤ Threshold (alpha+eta) alpha) (S : Finset (Edge n)) (A : Edge n → G)
    (Q : Finset (Plaquette n)) : Summable (AA beta eta S A Q) :=
  summable_of_sum_le (p4Q2PZ37AXU_anchored_nonneg beta eta S A Q)
    (p4Q2PZ37AXU_anchored_finite_bound beta eta alpha ha hb S A Q)

theorem p4Q2PZ37AXU_anchored_tsum_bound (beta eta alpha : ℝ) (ha : 0 < alpha)
    (hb : |beta| ≤ Threshold (alpha+eta) alpha) (S : Finset (Edge n)) (A : Edge n → G)
    (Q : Finset (Plaquette n)) :
    (∑' y : FI n, AA beta eta S A Q y) ≤ (Q.card : ℝ) * (alpha/21) :=
  Real.tsum_le_of_sum_le (p4Q2PZ37AXU_anchored_nonneg beta eta S A Q)
    (p4Q2PZ37AXU_anchored_finite_bound beta eta alpha ha hb S A Q)

local notation "Patch" => p4Q2PZ37AXT_patch
local notation "Mix" => p4Q2PZ37AXT_mixedTerm
local notation "ML" => p4Q2PZ37AXT_mixedLog
local notation "Sep" => p4Q2PZ37AXT_separated

def p4Q2PZ37AXU_envelope (beta eta : ℝ) (S D E : Finset (Edge n))
    (A B C : Edge n → G) (y : FI n) : ℝ :=
  AA beta eta S (Patch E (Patch D A B) C) (QFaces D) y +
  AA beta eta S (Patch D A B) (QFaces D) y +
  AA beta eta S (Patch E A C) (QFaces D) y + AA beta eta S A (QFaces D) y
local notation "Env" => p4Q2PZ37AXU_envelope

theorem p4Q2PZ37AXU_mixed_bound (beta eta : ℝ) (he : 0 ≤ eta)
    (S D E : Finset (Edge n)) (A B C : Edge n → G) (y : FI n) (d : ℕ) (hsep : Sep D E d) :
    |Mix beta S D E A B C y| ≤ Real.exp (-eta * (d : ℝ)) * Env beta eta S D E A B C y := by
  by_cases h : Hit (QFaces D) y
  · simpa only [p4Q2PZ37AXU_envelope,p4Q2PZ37AXU_anchoredAbs,if_pos h,
      p4Q2PZ37AXT_envelope] using p4Q2PZ37AXT_mixed_bound beta eta he S D E A B C y d hsep
  · rw [p4Q2PZ37AXT_mixed_zero_left beta S D E A B C y
      (p4Q2PZ37AXU_no_hit_disjoint D y h),abs_zero]
    simp [p4Q2PZ37AXU_envelope,p4Q2PZ37AXU_anchoredAbs,h]

theorem p4Q2PZ37AXU_envelope_bound (beta eta alpha : ℝ) (ha : 0 < alpha)
    (hb : |beta| ≤ Threshold (alpha+eta) alpha) (S D E : Finset (Edge n)) (A B C : Edge n → G) :
    Summable (Env beta eta S D E A B C) ∧
      (∑' y : FI n, Env beta eta S D E A B C y) ≤ 4 * (((QFaces D).card : ℝ) * (alpha/21)) := by
  let A11 := Patch E (Patch D A B) C
  let A10 := Patch D A B
  let A01 := Patch E A C
  have hs (X : Edge n → G) := p4Q2PZ37AXU_anchored_summable beta eta alpha ha hb S X (QFaces D)
  have ht (X : Edge n → G) := p4Q2PZ37AXU_anchored_tsum_bound beta eta alpha ha hb S X (QFaces D)
  have h01 := (hs A11).add (hs A10)
  have h012 := h01.add (hs A01)
  refine ⟨h012.add (hs A),?_⟩
  change (∑' y : FI n, (AA beta eta S A11 (QFaces D) y + AA beta eta S A10 (QFaces D) y +
      AA beta eta S A01 (QFaces D) y + AA beta eta S A (QFaces D) y)) ≤ _
  rw [h012.tsum_add (hs A),h01.tsum_add (hs A01),(hs A11).tsum_add (hs A10)]
  linarith [ht A11,ht A10,ht A01,ht A]

theorem p4Q2PZ37AXU_mixed_log_anchored_bound (beta eta alpha : ℝ)
    (ha : 0 < alpha) (he : 0 < eta) (hb : |beta| ≤ Threshold (alpha+eta) alpha)
    (S D E : Finset (Edge n)) (A B C : Edge n → G) (d : ℕ) (hsep : Sep D E d) :
    |ML beta S D E A B C| ≤
      (4 * (((QFaces D).card : ℝ) * (alpha/21))) * Real.exp (-eta * (d : ℝ)) := by
  have hb0 := hb.trans (p4Q2PZ37AXT_threshold_le alpha eta ha he.le)
  obtain ⟨hs,hsum⟩ := p4Q2PZ37AXU_envelope_bound beta eta alpha ha hb S D E A B C
  rw [p4Q2PZ37AXT_mixed_log_series beta alpha ha hb0 S D E A B C]
  have hdom : ∀ y : FI n, ‖Mix beta S D E A B C y‖ ≤
      Real.exp (-eta * (d : ℝ)) * Env beta eta S D E A B C y := by
    intro y
    rw [Real.norm_eq_abs]
    exact p4Q2PZ37AXU_mixed_bound beta eta he.le S D E A B C y d hsep
  calc
    _ = ‖∑' y : FI n, Mix beta S D E A B C y‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' y : FI n, Real.exp (-eta * (d : ℝ)) * Env beta eta S D E A B C y :=
      tsum_of_norm_bounded (hs.mul_left _).hasSum hdom
    _ = Real.exp (-eta * (d : ℝ)) * (∑' y : FI n, Env beta eta S D E A B C y) := tsum_mul_left
    _ ≤ _ := by
      rw [mul_comm (4 * (((QFaces D).card : ℝ) * (alpha/21)))]
      exact mul_le_mul_of_nonneg_left hsum (Real.exp_nonneg _)

end Anchor
end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXU_reedge
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXU_reedge_or
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXU_reedge_ordered
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXU_reedge_inverse
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXU_moveEdges
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXU_image_pair
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXU_pair_image
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXU_move_adj
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXU_moveIso
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXU_move_inverse
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXU_move_card
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXU_connected_ordered
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXU_move_connected
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXU_ursell_relabel
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXU_coefficient_relabel
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXU_anchorFaces
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXU_touch
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXU_hit
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXU_no_hit_disjoint
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXU_Marked
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXU_markSwap
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXU_markSwap_involutive
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXU_swap_root
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXU_full_swap
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXU_choose
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXU_choose_touch
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXU_code
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXU_code_injective
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXU_code_root
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXU_code_full
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXU_root_factor
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXU_polymer_bound
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXU_rooted_finite_bound
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXU_anchoredAbs
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXU_anchored_nonneg
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXU_anchored_finite_bound
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXU_anchored_summable
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXU_anchored_tsum_bound
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXU_envelope
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXU_mixed_bound
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXU_envelope_bound
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXU_mixed_log_anchored_bound
