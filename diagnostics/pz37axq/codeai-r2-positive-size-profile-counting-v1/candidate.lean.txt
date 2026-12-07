import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineLabelledExponentialNormalizationV5_PZ37AXP
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic

/-! Positive ordered size profiles of the actual AXN/AXP partitions.
Color each original vertex by its unique ordered block; recover the
actual nonempty blocks as finite fibers. Decorate each fiber by its
own label equivalence and count by a global finite label equivalence,
as in AWL. Empty vertex and component sets remain allowed. The finite
coefficient formula uses exact k! and d!; no infinite-series assertion. -/
namespace MGAP4D.MathlibAnalytic
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option synthInstance.maxHeartbeats 600000
set_option maxRecDepth 6000

local notation "Part" => p4Q2PZ37AXN_Partition
local notation "Blocks" => p4Q2PZ37AXP_Blocks
variable {k d : ℕ}

abbrev p4Q2PZ37AXQ_Ordered (k d : ℕ) := Σ F : Part k, Fin d ≃ Blocks F
local notation "Ordered" => p4Q2PZ37AXQ_Ordered

abbrev p4Q2PZ37AXQ_SizeFiber (k : ℕ) (s : Fin d → ℕ) :=
  {x : Ordered k d // ∀ i, (x.2 i).1.card = s i}
local notation "SF" => p4Q2PZ37AXQ_SizeFiber

abbrev p4Q2PZ37AXQ_Color (k : ℕ) (s : Fin d → ℕ) :=
  {f : Fin k → Fin d // ∀ i, Fintype.card {v : Fin k // f v = i} = s i}
local notation "Color" => p4Q2PZ37AXQ_Color

def p4Q2PZ37AXQ_colorBlock (f : Fin k → Fin d) (i : Fin d) : Finset (Fin k) :=
  Finset.univ.filter (fun v => f v = i)
local notation "CB" => p4Q2PZ37AXQ_colorBlock

theorem p4Q2PZ37AXQ_colorBlock_mem (f : Fin k → Fin d) (i : Fin d) (v : Fin k) :
    v ∈ CB f i ↔ f v = i := by
  simp [p4Q2PZ37AXQ_colorBlock]

theorem p4Q2PZ37AXQ_colorBlock_card (f : Fin k → Fin d) (i : Fin d) :
    (CB f i).card = Fintype.card {v : Fin k // f v = i} := by
  symm
  exact Fintype.card_subtype (fun v : Fin k => f v = i)

theorem p4Q2PZ37AXQ_index_exists (x : Ordered k d) (v : Fin k) :
    ∃ i : Fin d, v ∈ (x.2 i).1 := by
  obtain ⟨B,hB,hv⟩ := x.1.2.1 v
  obtain ⟨i,hi⟩ := x.2.surjective ⟨B,hB⟩
  refine ⟨i,?_⟩
  rw [hi]
  exact hv

def p4Q2PZ37AXQ_index (x : Ordered k d) (v : Fin k) : Fin d :=
  Classical.choose (p4Q2PZ37AXQ_index_exists x v)
local notation "Idx" => p4Q2PZ37AXQ_index

theorem p4Q2PZ37AXQ_index_mem (x : Ordered k d) (v : Fin k) :
    v ∈ (x.2 (Idx x v)).1 :=
  Classical.choose_spec (p4Q2PZ37AXQ_index_exists x v)

theorem p4Q2PZ37AXQ_index_iff (x : Ordered k d) (v : Fin k) (i : Fin d) :
    Idx x v = i ↔ v ∈ (x.2 i).1 := by
  constructor
  · intro h
    rw [← h]
    exact p4Q2PZ37AXQ_index_mem x v
  · intro hv
    apply x.2.injective
    apply Subtype.ext
    exact x.1.2.2.2 _ (x.2 (Idx x v)).2 _ (x.2 i).2 v
      (p4Q2PZ37AXQ_index_mem x v) hv

theorem p4Q2PZ37AXQ_index_block (x : Ordered k d) (i : Fin d) :
    CB (Idx x) i = (x.2 i).1 := by
  ext v
  rw [p4Q2PZ37AXQ_colorBlock_mem,p4Q2PZ37AXQ_index_iff]

def p4Q2PZ37AXQ_toColor (s : Fin d → ℕ) (x : SF k s) : Color k s :=
  ⟨Idx x.1, fun i => by
    rw [← p4Q2PZ37AXQ_colorBlock_card,p4Q2PZ37AXQ_index_block]
    exact x.2 i⟩

theorem p4Q2PZ37AXQ_index_injective : Function.Injective (Idx : Ordered k d → Fin k → Fin d) := by
  rintro ⟨F,o⟩ ⟨G,q⟩ h
  have hb : ∀ i, (o i).1 = (q i).1 := by
    intro i
    rw [← p4Q2PZ37AXQ_index_block (⟨F,o⟩ : Ordered k d) i,
      ← p4Q2PZ37AXQ_index_block (⟨G,q⟩ : Ordered k d) i,h]
  have hp : F = G := by
    apply Subtype.ext
    ext B
    constructor
    · intro hB
      obtain ⟨i,hi⟩ := o.surjective ⟨B,hB⟩
      have hv : (o i).1 = B := congrArg Subtype.val hi
      rw [← hv,hb i]
      exact (q i).2
    · intro hB
      obtain ⟨i,hi⟩ := q.surjective ⟨B,hB⟩
      have hv : (q i).1 = B := congrArg Subtype.val hi
      rw [← hv,← hb i]
      exact (o i).2
  subst G
  have ho : o = q := by
    apply Equiv.ext
    intro i
    exact Subtype.ext (hb i)
  subst q
  rfl

theorem p4Q2PZ37AXQ_color_nonempty (s : Fin d → ℕ) (hs : ∀ i, 0 < s i)
    (f : Color k s) (i : Fin d) : (CB f.1 i).Nonempty := by
  apply Finset.card_pos.mp
  rw [p4Q2PZ37AXQ_colorBlock_card,f.2 i]
  exact hs i

def p4Q2PZ37AXQ_colorPartition (s : Fin d → ℕ) (hs : ∀ i, 0 < s i)
    (f : Color k s) : Part k :=
  ⟨Finset.univ.image (CB f.1), by
    refine ⟨?_,?_,?_⟩
    · intro v
      exact ⟨CB f.1 (f.1 v),Finset.mem_image_of_mem _ (Finset.mem_univ _),
        (p4Q2PZ37AXQ_colorBlock_mem _ _ _).2 rfl⟩
    · intro B hB
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hB
      exact p4Q2PZ37AXQ_color_nonempty s hs f i
    · intro B hB C hC v hv hw
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hB
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hC
      have hi := (p4Q2PZ37AXQ_colorBlock_mem f.1 i v).1 hv
      have hj := (p4Q2PZ37AXQ_colorBlock_mem f.1 j v).1 hw
      rw [← hi,← hj]⟩
local notation "CP" => p4Q2PZ37AXQ_colorPartition

def p4Q2PZ37AXQ_colorOrder (s : Fin d → ℕ) (hs : ∀ i, 0 < s i)
    (f : Color k s) : Fin d ≃ Blocks (CP s hs f) :=
  Equiv.ofBijective (fun i => ⟨CB f.1 i,Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩) (by
    constructor
    · intro i j hij
      have h : CB f.1 i = CB f.1 j := congrArg Subtype.val hij
      obtain ⟨v,hv⟩ := p4Q2PZ37AXQ_color_nonempty s hs f i
      have hw : v ∈ CB f.1 j := h ▸ hv
      exact ((p4Q2PZ37AXQ_colorBlock_mem f.1 i v).1 hv).symm.trans
        ((p4Q2PZ37AXQ_colorBlock_mem f.1 j v).1 hw)
    · intro B
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp B.2
      exact ⟨i,Subtype.ext hi⟩)

def p4Q2PZ37AXQ_fromColor (s : Fin d → ℕ) (hs : ∀ i, 0 < s i)
    (f : Color k s) : SF k s :=
  ⟨⟨CP s hs f,p4Q2PZ37AXQ_colorOrder s hs f⟩,fun i => by
    change (CB f.1 i).card = s i
    rw [p4Q2PZ37AXQ_colorBlock_card,f.2 i]⟩

theorem p4Q2PZ37AXQ_toColor_surjective (s : Fin d → ℕ) (hs : ∀ i, 0 < s i) :
    Function.Surjective (p4Q2PZ37AXQ_toColor (k := k) s) := by
  intro f
  refine ⟨p4Q2PZ37AXQ_fromColor s hs f,?_⟩
  apply Subtype.ext
  funext v
  change Idx (p4Q2PZ37AXQ_fromColor s hs f).1 v = f.1 v
  apply (p4Q2PZ37AXQ_index_iff _ _ _).2
  change v ∈ CB f.1 (f.1 v)
  exact (p4Q2PZ37AXQ_colorBlock_mem _ _ _).2 rfl

def p4Q2PZ37AXQ_sizeColorEquiv (s : Fin d → ℕ) (hs : ∀ i, 0 < s i) :
    SF k s ≃ Color k s :=
  Equiv.ofBijective (p4Q2PZ37AXQ_toColor s) ⟨by
    intro x y h
    apply Subtype.ext
    apply p4Q2PZ37AXQ_index_injective
    exact congrArg Subtype.val h,
    p4Q2PZ37AXQ_toColor_surjective s hs⟩

abbrev p4Q2PZ37AXQ_Slots (s : Fin d → ℕ) := Σ i : Fin d, Fin (s i)
local notation "Slots" => p4Q2PZ37AXQ_Slots

def p4Q2PZ37AXQ_labelFiber (s : Fin d → ℕ) (i : Fin d) :
    {z : Slots s // z.1 = i} ≃ Fin (s i) where
  toFun z := z.2 ▸ z.1.2
  invFun j := ⟨⟨i,j⟩,rfl⟩
  left_inv := by
    rintro ⟨⟨a,j⟩,h⟩
    cases h
    rfl
  right_inv := fun _ => rfl

abbrev p4Q2PZ37AXQ_Frame (s : Fin d → ℕ) (f : Color k s) :=
  ∀ i : Fin d, {v : Fin k // f.1 v = i} ≃ {z : Slots s // z.1 = i}
local notation "Frame" => p4Q2PZ37AXQ_Frame

abbrev p4Q2PZ37AXQ_Decorated (k : ℕ) (s : Fin d → ℕ) := Σ f : Color k s, Frame s f
local notation "Decor" => p4Q2PZ37AXQ_Decorated

def p4Q2PZ37AXQ_colorOf (s : Fin d → ℕ) (e : Fin k ≃ Slots s) : Color k s :=
  ⟨fun v => (e v).1,fun i => by
    simpa only [Fintype.card_fin] using Fintype.card_congr
      ((e.subtypeEquivOfSubtype (p := fun z : Slots s => z.1 = i)).trans
        (p4Q2PZ37AXQ_labelFiber s i))⟩

def p4Q2PZ37AXQ_extract (s : Fin d → ℕ) (e : Fin k ≃ Slots s) : Decor k s :=
  ⟨p4Q2PZ37AXQ_colorOf s e,fun i => e.subtypeEquivOfSubtype (p := fun z : Slots s => z.1 = i)⟩

def p4Q2PZ37AXQ_pack (s : Fin d → ℕ) (x : Decor k s) : Fin k ≃ Slots s :=
  Equiv.ofFiberEquiv (f := x.1.1) (g := fun z : Slots s => z.1) x.2

theorem p4Q2PZ37AXQ_pack_map (s : Fin d → ℕ) (x : Decor k s) (v : Fin k) :
    (p4Q2PZ37AXQ_pack s x v).1 = x.1.1 v :=
  Equiv.ofFiberEquiv_map x.2 v

theorem p4Q2PZ37AXQ_pack_extract (s : Fin d → ℕ) (e : Fin k ≃ Slots s) :
    p4Q2PZ37AXQ_pack s (p4Q2PZ37AXQ_extract s e) = e := by
  apply Equiv.ext
  intro v
  rfl

theorem p4Q2PZ37AXQ_pack_injective (s : Fin d → ℕ) :
    Function.Injective (p4Q2PZ37AXQ_pack (k := k) s) := by
  rintro ⟨C,a⟩ ⟨D,b⟩ h
  have hc : C = D := by
    apply Subtype.ext
    funext v
    calc
      C.1 v = (p4Q2PZ37AXQ_pack s ⟨C,a⟩ v).1 := (p4Q2PZ37AXQ_pack_map s ⟨C,a⟩ v).symm
      _ = (p4Q2PZ37AXQ_pack s ⟨D,b⟩ v).1 := congrArg (fun e : Fin k ≃ Slots s => (e v).1) h
      _ = D.1 v := p4Q2PZ37AXQ_pack_map s ⟨D,b⟩ v
  subst D
  have hf : a = b := by
    funext i
    apply Equiv.ext
    intro v
    apply Subtype.ext
    rcases v with ⟨v,hv⟩
    subst i
    exact congrArg (fun e : Fin k ≃ Slots s => e v) h
  subst b
  rfl

def p4Q2PZ37AXQ_decorEquiv (k : ℕ) (s : Fin d → ℕ) :
    Decor k s ≃ (Fin k ≃ Slots s) :=
  Equiv.ofBijective (p4Q2PZ37AXQ_pack s)
    ⟨p4Q2PZ37AXQ_pack_injective s,fun e => ⟨p4Q2PZ37AXQ_extract s e,p4Q2PZ37AXQ_pack_extract s e⟩⟩

local instance (f : Fin k → Fin d) (i : Fin d) :
    DecidableEq {v : Fin k // f v = i} := Classical.decEq _
local instance (s : Fin d → ℕ) (i : Fin d) :
    DecidableEq {z : Slots s // z.1 = i} := Classical.decEq _
local instance (s : Fin d → ℕ) (i : Fin d) :
    Fintype {z : Slots s // z.1 = i} :=
  Fintype.ofEquiv (Fin (s i)) (p4Q2PZ37AXQ_labelFiber s i).symm

local instance axqFrameFintype (s : Fin d → ℕ) (f : Color k s) : Fintype (Frame s f) := by
  change Fintype (∀ i : Fin d, {v : Fin k // f.1 v = i} ≃ {z : Slots s // z.1 = i})
  infer_instance
local instance axqDecorFintype (k : ℕ) (s : Fin d → ℕ) : Fintype (Decor k s) :=
  @Sigma.instFintype (Color k s) (fun f => Frame s f) (fun f => axqFrameFintype s f) inferInstance

theorem p4Q2PZ37AXQ_frame_card (s : Fin d → ℕ) (f : Color k s) :
    Fintype.card (Frame s f) = ∏ i : Fin d, Nat.factorial (s i) := by
  let B : Fin d → Type := fun i => {v : Fin k // f.1 v = i} ≃ {z : Slots s // z.1 = i}
  let dec : DecidableEq (Fin d) := inferInstance
  let ft : Fintype (Fin d) := inferInstance
  let g : ∀ i : Fin d, Fintype (B i) := fun i => by
    change Fintype ({v : Fin k // f.1 v = i} ≃ {z : Slots s // z.1 = i})
    infer_instance
  calc
    _ = @Fintype.card (∀ i, B i) (@Pi.instFintype (Fin d) B dec ft g) :=
      congrArg (fun t : Fintype (Frame s f) => @Fintype.card _ t) (Subsingleton.elim _ _)
    _ = ∏ i : Fin d, @Fintype.card (B i) (g i) :=
      @Fintype.card_pi (ι := Fin d) (α := B) dec ft g
    _ = _ := by
      apply Finset.prod_congr rfl
      intro i _
      have hc : Fintype.card {v : Fin k // f.1 v = i} = s i := f.2 i
      have hl : Fintype.card {z : Slots s // z.1 = i} = s i := by
        simpa only [Fintype.card_fin] using Fintype.card_congr (p4Q2PZ37AXQ_labelFiber s i)
      let e := Fintype.equivOfCardEq (hc.trans hl.symm)
      let I : Type := {v : Fin k // f.1 v = i}
      let J : Type := {z : Slots s // z.1 = i}
      let di : DecidableEq I := Classical.decEq _
      let dj : DecidableEq J := Classical.decEq _
      let fi : Fintype I := by change Fintype {v : Fin k // f.1 v = i}; infer_instance
      let fj : Fintype J := by change Fintype {z : Slots s // z.1 = i}; infer_instance
      have hi : @Fintype.card I fi = s i := by
        calc
          _ = Fintype.card {v : Fin k // f.1 v = i} :=
            congrArg (fun t : Fintype I => @Fintype.card I t) (Subsingleton.elim _ _)
          _ = _ := hc
      calc
        _ = @Fintype.card (I ≃ J) (@Equiv.instFintype I J di dj fi fj) :=
          congrArg (fun t : Fintype (I ≃ J) => @Fintype.card _ t) (Subsingleton.elim _ _)
        _ = Nat.factorial (@Fintype.card I fi) := @Fintype.card_equiv I J di dj fi fj e
        _ = _ := congrArg Nat.factorial hi

theorem p4Q2PZ37AXQ_decor_card (s : Fin d → ℕ) :
    Fintype.card (Decor k s) = Fintype.card (Color k s) * ∏ i : Fin d, Nat.factorial (s i) := by
  change Fintype.card (Σ f : Color k s, Frame s f) = _
  rw [Fintype.card_sigma]
  calc
    _ = ∑ _f : Color k s, ∏ i : Fin d, Nat.factorial (s i) :=
      Finset.sum_congr rfl (fun f _ => p4Q2PZ37AXQ_frame_card s f)
    _ = _ := by simp

theorem p4Q2PZ37AXQ_factorial_count (s : Fin d → ℕ) (hs : ∀ i, 0 < s i)
    (hm : (∑ i : Fin d, s i) = k) :
    Fintype.card (SF k s) * ∏ i : Fin d, Nat.factorial (s i) = Nat.factorial k := by
  let e : Fin k ≃ Slots s := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin,Fintype.card_sigma]
    simpa only [Fintype.card_fin] using hm.symm)
  calc
    _ = Fintype.card (Color k s) * ∏ i : Fin d, Nat.factorial (s i) := by
      rw [Fintype.card_congr (p4Q2PZ37AXQ_sizeColorEquiv s hs)]
    _ = Fintype.card (Decor k s) := (p4Q2PZ37AXQ_decor_card s).symm
    _ = Fintype.card (Fin k ≃ Slots s) := Fintype.card_congr (p4Q2PZ37AXQ_decorEquiv k s)
    _ = Nat.factorial k := by rw [Fintype.card_equiv e,Fintype.card_fin]

theorem p4Q2PZ37AXQ_profile_weight (s : Fin d → ℕ) (C : ℕ → ℝ) :
    (∑ x : SF k s, ∏ i : Fin d,
      (Nat.factorial (x.1.2 i).1.card : ℝ) * C (x.1.2 i).1.card) =
      if (∀ i, 0 < s i) ∧ (∑ i : Fin d, s i) = k then
        (Nat.factorial k : ℝ) * ∏ i : Fin d, C (s i) else 0 := by
  by_cases h : (∀ i, 0 < s i) ∧ (∑ i : Fin d, s i) = k
  · rw [if_pos h]
    have hc : (Fintype.card (SF k s) : ℝ) * (∏ i : Fin d, (Nat.factorial (s i) : ℝ)) =
        (Nat.factorial k : ℝ) := by
      exact_mod_cast p4Q2PZ37AXQ_factorial_count s h.1 h.2
    calc
      _ = ∑ _x : SF k s, ∏ i : Fin d, (Nat.factorial (s i) : ℝ) * C (s i) := by
        apply Finset.sum_congr rfl
        intro x _
        apply Finset.prod_congr rfl
        intro i _
        rw [x.2 i]
      _ = _ := by
        simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Finset.prod_mul_distrib,← mul_assoc,hc]
  · haveI : IsEmpty (SF k s) := ⟨fun x => h ⟨fun i => by
        rw [← x.2 i]
        exact p4Q2PZ37AXP_ordered_size_pos x.1.1 x.1.2 i,
      by
        simp only [← x.2]
        exact p4Q2PZ37AXP_ordered_size_sum x.1.1 x.1.2⟩⟩
    rw [if_neg h]
    simp

abbrev p4Q2PZ37AXQ_SizeCode (k d : ℕ) := Fin d → Fin (k+1)
local notation "SC" => p4Q2PZ37AXQ_SizeCode

def p4Q2PZ37AXQ_sizeCode (x : Ordered k d) : SC k d :=
  fun i => ⟨(x.2 i).1.card,by
    have h : (x.2 i).1.card ≤ k := by simpa using Finset.card_le_univ (x.2 i).1
    omega⟩

def p4Q2PZ37AXQ_profileEquiv (k d : ℕ) :
    Ordered k d ≃ (Σ p : SC k d, SF k (fun i => (p i).val)) where
  toFun x := ⟨p4Q2PZ37AXQ_sizeCode x,⟨x,fun _ => rfl⟩⟩
  invFun x := x.2.1
  left_inv _ := rfl
  right_inv := by
    rintro ⟨p,⟨x,h⟩⟩
    have hp : p4Q2PZ37AXQ_sizeCode x = p := by
      funext i
      exact Fin.ext (h i)
    subst p
    rfl

theorem p4Q2PZ37AXQ_ordered_profile_sum (C : ℕ → ℝ) :
    (∑ x : Ordered k d, ∏ i : Fin d, (Nat.factorial (x.2 i).1.card : ℝ) * C (x.2 i).1.card) =
      ∑ p : SC k d, if (∀ i, 0 < (p i).val) ∧ (∑ i : Fin d, (p i).val) = k then
        (Nat.factorial k : ℝ) * ∏ i : Fin d, C (p i).val else 0 := by
  calc
    _ = ∑ x : (Σ p : SC k d, SF k (fun i => (p i).val)),
        ∏ i : Fin d, (Nat.factorial (x.2.1.2 i).1.card : ℝ) * C (x.2.1.2 i).1.card := by
      apply Fintype.sum_equiv (p4Q2PZ37AXQ_profileEquiv k d)
      intro x
      rfl
    _ = ∑ p : SC k d, ∑ x : SF k (fun i => (p i).val),
        ∏ i : Fin d, (Nat.factorial (x.1.2 i).1.card : ℝ) * C (x.1.2 i).1.card :=
      Fintype.sum_sigma' (ι := SC k d)
        (α := fun p : SC k d => SF k (fun i => (p i).val))
        (fun (p : SC k d) (x : SF k (fun i => (p i).val)) =>
          ∏ i : Fin d, (Nat.factorial (x.1.2 i).1.card : ℝ) * C (x.1.2 i).1.card)
    _ = _ := Finset.sum_congr rfl (fun p _ => p4Q2PZ37AXQ_profile_weight (fun i => (p i).val) C)

section Genuine
local notation "Plaquette" => PeriodicHypercubicPlaquette
local notation "Label" => p4Q2PZ37AXE_Label
local notation "CC" => p4Q2PZ37AXP_connectedCoeff
local notation "MC" => p4Q2PZ37AXP_mayerCoeff
variable {n : ℕ} [NeZero n] (u : Finset (Plaquette n → ℕ))

theorem p4Q2PZ37AXQ_finite_exponential_coefficient (w : Label u → ℝ) :
    MC u w k = ∑ j : Fin (k+1),
      (∑ p : SC k j.val, if (∀ i, 0 < (p i).val) ∧ (∑ i : Fin j.val, (p i).val) = k then
        ∏ i : Fin j.val, CC u w (p i).val else 0) / (Nat.factorial j.val : ℝ) := by
  rw [p4Q2PZ37AXP_ordered_coefficient]
  rw [Finset.sum_comm,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_div,div_div]
  have h : (∑ F : Part k, ∑ o : Fin j.val ≃ Blocks F,
      ∏ i : Fin j.val, (Nat.factorial (o i).1.card : ℝ) * CC u w (o i).1.card) =
      ∑ x : Ordered k j.val, ∏ i : Fin j.val,
        (Nat.factorial (x.2 i).1.card : ℝ) * CC u w (x.2 i).1.card :=
    (Fintype.sum_sigma' (fun F (o : Fin j.val ≃ Blocks F) =>
      ∏ i : Fin j.val, (Nat.factorial (o i).1.card : ℝ) * CC u w (o i).1.card)).symm
  rw [h,p4Q2PZ37AXQ_ordered_profile_sum]
  have hscale :
      (∑ p : SC k j.val, if (∀ i, 0 < (p i).val) ∧ (∑ i : Fin j.val, (p i).val) = k then
        (Nat.factorial k : ℝ) * ∏ i : Fin j.val, CC u w (p i).val else 0) =
      (Nat.factorial k : ℝ) * (∑ p : SC k j.val,
        if (∀ i, 0 < (p i).val) ∧ (∑ i : Fin j.val, (p i).val) = k then
          ∏ i : Fin j.val, CC u w (p i).val else 0) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hp : (∀ i, 0 < (p i).val) ∧ (∑ i : Fin j.val, (p i).val) = k
    · simp only [if_pos hp]
    · simp only [if_neg hp,mul_zero]
  rw [hscale,mul_comm (Nat.factorial j.val : ℝ)]
  exact mul_div_mul_left _ _ (show (Nat.factorial k : ℝ) ≠ 0 by positivity)
end Genuine
end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXQ_Ordered
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXQ_SizeFiber
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXQ_Color
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXQ_colorBlock
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXQ_colorBlock_mem
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXQ_colorBlock_card
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXQ_index_exists
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXQ_index
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXQ_index_mem
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXQ_index_iff
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXQ_index_block
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXQ_toColor
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXQ_index_injective
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXQ_color_nonempty
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXQ_colorPartition
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXQ_colorOrder
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXQ_fromColor
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXQ_toColor_surjective
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXQ_sizeColorEquiv
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXQ_Slots
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXQ_labelFiber
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXQ_Frame
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXQ_Decorated
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXQ_colorOf
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXQ_extract
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXQ_pack
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXQ_pack_map
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXQ_pack_extract
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXQ_pack_injective
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXQ_decorEquiv
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXQ_frame_card
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXQ_decor_card
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXQ_factorial_count
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXQ_profile_weight
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXQ_SizeCode
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXQ_sizeCode
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXQ_profileEquiv
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXQ_ordered_profile_sum
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXQ_finite_exponential_coefficient
