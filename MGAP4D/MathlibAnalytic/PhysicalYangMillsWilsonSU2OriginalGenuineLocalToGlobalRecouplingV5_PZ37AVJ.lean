import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuinePentagonCoherenceV5_PZ37AVI
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic

/-! AVJ R4A: local-to-global sewing on the genuine four-leaf carrier.
Fix the shared triple channel and retain the canonical internal tensor
carrier. Both AVH families, sewn with the actual outer trivalent basis,
generate the entire supported sector. The local F-matrix acts on the
redundant sewn columns, with the corresponding Gram congruence. This
does not assert that redundant columns are an orthonormal basis. -/
namespace MGAP4D.MathlibAnalytic
open scoped Topology Classical BigOperators Kronecker InnerProductSpace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 2000

local notation "Word" => p4Q2PZ37AUJ_Word
local notation "P" => p4Q2PZ37AUS_channel
local notation "IT" => p4Q2PZ37AUM_intertwines
local notation "K" => p4Q2PZ37AVB_kron
local notation "E" => p4Q2PZ37AVB_input
local notation "TQ" => p4Q2PZ37AVE_totalProject
local notation "I3" => p4Q2PZ37AVE_tripleInput
local notation "Sp" => p4Q2PZ37AVG_supportedSpace
local notation "Br" => p4Q2PZ37AVC_branchSpace
local notation "J" => p4Q2PZ37AVH_project
local notation "Flat" => p4Q2PZ37AVC_flat
local notation "Idx" => p4Q2PZ37AVD_Index
local notation "VJ" => p4Q2PZ37AVC_vertexProject
local notation "BA" => p4Q2PZ37AVD_branchBasis
local notation "O" => p4Q2PZ37AVH_overlap
private abbrev AVJMat (a b : ℕ) := Matrix (Word a) (Word b) ℝ

section Triple
variable (a b c j k l t : ℕ)
local notation "p" => (a+b+c)
local notation "A" => (TQ a b c j k l t)

theorem p4Q2PZ37AVJ_triple_inter : IT p p A := by
  unfold p4Q2PZ37AVE_totalProject
  exact p4Q2PZ37AUM_inter_comp _ _ _ _ _
    (p4Q2PZ37AVC_input_inter a b c j k l) (p4Q2PZ37AUS_channel_inter p t)

theorem p4Q2PZ37AVJ_triple_idem : A*A=A := by
  let B := I3 a b c j k l
  have hB : B*B=B := p4Q2PZ37AVC_input_idempotent a b c j k l
  have hc : B*P p t=P p t*B :=
    p4Q2PZ37AUS_channel_natural p p t B (p4Q2PZ37AVC_input_inter a b c j k l)
  change (B*P p t)*(B*P p t)=B*P p t
  calc
    _ = B*(P p t*B)*P p t := by simp only [Matrix.mul_assoc]
    _ = (B*B)*(P p t*P p t) := by rw [← hc]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [hB,p4Q2PZ37AUU_channel_idempotent]

theorem p4Q2PZ37AVJ_triple_source : A*P p t=A := by
  unfold p4Q2PZ37AVE_totalProject
  rw [Matrix.mul_assoc,p4Q2PZ37AUU_channel_idempotent]

theorem p4Q2PZ37AVJ_triple_target : P p t*A=A := by
  rw [← p4Q2PZ37AUS_channel_natural p p t A
    (p4Q2PZ37AVJ_triple_inter a b c j k l t)]
  exact p4Q2PZ37AVJ_triple_source a b c j k l t

theorem p4Q2PZ37AVJ_triple_mem : A ∈ Sp p p t A :=
  (p4Q2PZ37AVG_supported_mem p p t A A).mpr
    ⟨p4Q2PZ37AVJ_triple_idem a b c j k l t,
     p4Q2PZ37AVJ_triple_source a b c j k l t,
     p4Q2PZ37AVJ_triple_inter a b c j k l t⟩
end Triple

section Sector
variable (a b c d q j k l m t s : ℕ)
local notation "p" => (a+b+c)
local notation "n" => (a+b+c+d)
local notation "A" => (TQ a b c j k l t)
local notation "H" => (K p d A (P d m))

def p4Q2PZ37AVJ_sector : AVJMat n n := H*P n s
local notation "Z" => (p4Q2PZ37AVJ_sector a b c d j k l m t s)

theorem p4Q2PZ37AVJ_input_idem : H*H=H := by
  rw [← p4Q2PZ37AVB_kron_mul,p4Q2PZ37AVJ_triple_idem,
    p4Q2PZ37AUU_channel_idempotent]

theorem p4Q2PZ37AVJ_input_inter : IT n n H :=
  p4Q2PZ37AVI_kron_inter p d _ _
    (p4Q2PZ37AVJ_triple_inter a b c j k l t) (p4Q2PZ37AUS_channel_inter d m)

theorem p4Q2PZ37AVJ_sector_inter : IT n n Z :=
  p4Q2PZ37AUM_inter_comp _ _ _ _ _
    (p4Q2PZ37AVJ_input_inter a b c d j k l m t)
    (p4Q2PZ37AUS_channel_inter n s)

theorem p4Q2PZ37AVJ_sector_idem : Z*Z=Z := by
  change p4Q2PZ37AVI_cut n H s * p4Q2PZ37AVI_cut n H s = p4Q2PZ37AVI_cut n H s
  rw [p4Q2PZ37AVI_cut_mul n H H s s
    (p4Q2PZ37AVJ_input_inter a b c d j k l m t),if_pos rfl,p4Q2PZ37AVJ_input_idem]

/-- The actual rectangular sewing, specialized to the canonical triple carrier. -/
def p4Q2PZ37AVJ_sew (C : AVJMat p p) (B : AVJMat n q) : AVJMat n q :=
  p4Q2PZ37AVE_sew (a+b) c d p q C B
local notation "Sew" => (p4Q2PZ37AVJ_sew a b c d q)

theorem p4Q2PZ37AVJ_sew_formula (C : AVJMat p p) (B : AVJMat n q) :
    Sew C B=K p d C 1*B := by
  unfold p4Q2PZ37AVJ_sew p4Q2PZ37AVE_sew
  rw [p4Q2PZ37AVE_rect_square]

theorem p4Q2PZ37AVJ_sew_mem (C : AVJMat p p) (B : AVJMat n q)
    (hC : C ∈ Sp p p t A) (hB : B ∈ Br p d q t m s) :
    Sew C B ∈ Sp n q s Z := by
  obtain ⟨hCA,hCP,hCI⟩ := (p4Q2PZ37AVG_supported_mem p p t A C).mp hC
  obtain ⟨⟨hBE,hBP⟩,hBI⟩ := (p4Q2PZ37AVC_branch_mem_iff p d q t m s B).mp hB
  have hI : IT n q (Sew C B) :=
    p4Q2PZ37AVE_sew_inter (a+b) c d p q C B hCI hBI
  have hR : Sew C B*P q s=Sew C B := by
    rw [p4Q2PZ37AVJ_sew_formula,Matrix.mul_assoc,hBP]
  have hP : P n s*Sew C B=Sew C B := by
    rw [← p4Q2PZ37AUS_channel_natural n q s _ hI,hR]
  have hH : H*Sew C B=Sew C B := by
    rw [p4Q2PZ37AVJ_sew_formula,← Matrix.mul_assoc,← p4Q2PZ37AVB_kron_mul,hCA,mul_one]
    calc
      K p d C (P d m)*B = (K p d C 1*E p d t m)*B := by
        unfold p4Q2PZ37AVB_input
        rw [← p4Q2PZ37AVB_kron_mul,hCP,one_mul]
      _ = _ := by rw [Matrix.mul_assoc,hBE]
  refine (p4Q2PZ37AVG_supported_mem n q s Z _).mpr ⟨?_,hR,hI⟩
  unfold p4Q2PZ37AVJ_sector
  rw [Matrix.mul_assoc,hP,hH]

/-- Every supported map factors through the actual triple projector, with
no rank or irreducibility assumption on the internal carrier. -/
theorem p4Q2PZ37AVJ_sector_factor (B : AVJMat n q)
    (hB : B ∈ Sp n q s Z) :
    B ∈ Br p d q t m s ∧ Sew A B=B := by
  obtain ⟨hZ,hP,hI⟩ := (p4Q2PZ37AVG_supported_mem n q s Z B).mp hB
  have hH : H*B=B := by
    calc
      _ = H*(Z*B) := by rw [hZ]
      _ = _ := by
        unfold p4Q2PZ37AVJ_sector
        rw [← Matrix.mul_assoc,← Matrix.mul_assoc,p4Q2PZ37AVJ_input_idem]
        exact hZ
  have hEH : E p d t m*H=H := by
    unfold p4Q2PZ37AVB_input
    rw [← p4Q2PZ37AVB_kron_mul,p4Q2PZ37AVJ_triple_target,
      p4Q2PZ37AUU_channel_idempotent]
  have hE : E p d t m*B=B := by
    calc
      _ = E p d t m*(H*B) := by rw [hH]
      _ = _ := by rw [← Matrix.mul_assoc,hEH,hH]
  refine ⟨(p4Q2PZ37AVC_branch_mem_iff p d q t m s B).mpr ⟨⟨hE,hP⟩,hI⟩,?_⟩
  rw [p4Q2PZ37AVJ_sew_formula]
  have hKH : K p d A 1*H=H := by
    rw [← p4Q2PZ37AVB_kron_mul,p4Q2PZ37AVJ_triple_idem,one_mul]
  calc
    _ = K p d A 1*(H*B) := by rw [hH]
    _ = _ := by rw [← Matrix.mul_assoc,hKH,hH]
end Sector

section Coordinates
variable {n q : ℕ} {I : Type}

def p4Q2PZ37AVJ_column (rowDegree colDegree : ℕ) {ι : Type}
    (frame : Matrix (Word (rowDegree+colDegree)) ι ℝ) (i : ι) : AVJMat rowDegree colDegree :=
  (Flat rowDegree colDegree).symm (fun w => frame w i)

theorem p4Q2PZ37AVJ_frame_expand [Fintype I] (L : Matrix (Word n) I ℝ)
    (D : AVJMat n n) (hD : L*L.transpose=D) (v : Word n → ℝ)
    (hv : D.mulVec v=v) :
    v = ∑ i : I, (L.transpose.mulVec v) i • (fun w => L w i) := by
  have h : L.mulVec (L.transpose.mulVec v)=v := by
    rw [Matrix.mulVec_mulVec,hD,hv]
  funext w
  have he := congrFun h w
  change (∑ i : I,L w i*(L.transpose.mulVec v) i)=v w at he
  rw [Finset.sum_apply]
  simpa only [Pi.smul_apply,smul_eq_mul,mul_comm] using he.symm
end Coordinates

section LocalFrame
variable (a b c j k l t : ℕ)
local notation "p" => (a+b+c)
local notation "A" => (TQ a b c j k l t)
local notation "D" => (J p p t A)

theorem p4Q2PZ37AVJ_column_mem {ι : Type} [Fintype ι] [DecidableEq ι]
    (frame : Matrix (Word (p+p)) ι ℝ) (hg : frame.transpose*frame=1)
    (hp : frame*frame.transpose=D) (i : ι) :
    p4Q2PZ37AVJ_column p p frame i ∈ Sp p p t A := by
  apply (p4Q2PZ37AVH_total_fixed a b c p j k l t _).mp
  unfold p4Q2PZ37AVJ_column
  rw [LinearEquiv.apply_symm_apply]
  have h : D*frame=frame := by
    rw [← hp,Matrix.mul_assoc,hg,Matrix.mul_one]
  funext w
  exact congrArg (fun M : Matrix (Word (p+p)) ι ℝ => M w i) h

theorem p4Q2PZ37AVJ_local_expand {ι : Type} [Fintype ι]
    (frame : Matrix (Word (p+p)) ι ℝ) (hp : frame*frame.transpose=D)
    (C : AVJMat p p) (hC : C ∈ Sp p p t A) :
    C=∑ i : ι,(frame.transpose.mulVec (Flat p p C)) i •
      p4Q2PZ37AVJ_column p p frame i := by
  have h := p4Q2PZ37AVJ_frame_expand frame D hp (Flat p p C)
    ((p4Q2PZ37AVH_total_fixed a b c p j k l t C).mpr hC)
  apply (Flat p p).injective
  rw [map_sum]
  simpa only [map_smul,p4Q2PZ37AVJ_column,LinearEquiv.apply_symm_apply] using h
end LocalFrame

/-- The actual frame is an explicit parameter, including its index type. -/
def p4Q2PZ37AVJ_generated (a b c d q m t s : ℕ) {ι : Type}
    (frame : Matrix (Word ((a+b+c)+(a+b+c))) ι ℝ) :
    Submodule ℝ (AVJMat (a+b+c+d) q) :=
  Submodule.span ℝ (Set.range (fun i : ι × Idx (VJ (a+b+c) d q t m s) =>
    p4Q2PZ37AVJ_sew a b c d q (p4Q2PZ37AVJ_column (a+b+c) (a+b+c) frame i.1)
      (BA (a+b+c) d q t m s i.2)))

section Generated
variable (a b c d q j k l m t s : ℕ)
local notation "p" => (a+b+c)
local notation "n" => (a+b+c+d)
local notation "A" => (TQ a b c j k l t)
local notation "D" => (J p p t A)
local notation "Z" => (p4Q2PZ37AVJ_sector a b c d j k l m t s)
local notation "Sew" => (p4Q2PZ37AVJ_sew a b c d q)

theorem p4Q2PZ37AVJ_sew_outer_span {ι : Type}
    (frame : Matrix (Word (p+p)) ι ℝ) (i : ι) (B : AVJMat n q)
    (hB : B ∈ Br p d q t m s) :
    Sew (p4Q2PZ37AVJ_column p p frame i) B ∈
      p4Q2PZ37AVJ_generated a b c d q m t s frame := by
  let C := p4Q2PZ37AVJ_column p p frame i
  let T : AVJMat n q →ₗ[ℝ] AVJMat n q :=
    { toFun := fun B' => Sew C B'
      map_add' := fun B' B'' => p4Q2PZ37AVF_sew_add_right (a+b) c d p q C B' B''
      map_smul' := fun r B' => p4Q2PZ37AVF_sew_smul_right (a+b) c d p q r C B' }
  have h : Br p d q t m s ≤ (p4Q2PZ37AVJ_generated a b c d q m t s frame).comap T := by
    rw [← p4Q2PZ37AVF_branch_span]
    apply Submodule.span_le.mpr
    rintro B' ⟨v,rfl⟩
    exact Submodule.subset_span ⟨(i,v),rfl⟩
  exact h hB

/-- No assumption on independence of the composed trivalent products. -/
theorem p4Q2PZ37AVJ_generated_complete {ι : Type} [Fintype ι] [DecidableEq ι]
    (frame : Matrix (Word (p+p)) ι ℝ) (hg : frame.transpose*frame=1)
    (hp : frame*frame.transpose=D) :
    p4Q2PZ37AVJ_generated a b c d q m t s frame = Sp n q s Z := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro C ⟨⟨i,v⟩,rfl⟩
    exact p4Q2PZ37AVJ_sew_mem a b c d q j k l m t s _ _
      (p4Q2PZ37AVJ_column_mem a b c j k l t frame hg hp i)
      (p4Q2PZ37AVD_branchBasis_mem p d q t m s v)
  · intro C hC
    obtain ⟨hB,hF⟩ := p4Q2PZ37AVJ_sector_factor a b c d q j k l m t s C hC
    have hA := p4Q2PZ37AVJ_local_expand a b c j k l t frame hp A
      (p4Q2PZ37AVJ_triple_mem a b c j k l t)
    let T := p4Q2PZ37AVI_sewLinear (a+b) c d p q C
    have he := congrArg (⇑T) hA
    rw [map_sum] at he
    simp only [map_smul] at he
    have hS : C=∑ i : ι,(frame.transpose.mulVec (Flat p p A)) i •
        Sew (p4Q2PZ37AVJ_column p p frame i) C :=
      hF.symm.trans he
    rw [hS]
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _
      (p4Q2PZ37AVJ_sew_outer_span a b c d q m t s frame i C hB))
end Generated

section Genuine
variable (a b c d q j k l m t s : ℕ)
local notation "p" => (a+b+c)
local notation "n" => (a+b+c+d)
local notation "Z" => (p4Q2PZ37AVJ_sector a b c d j k l m t s)
local notation "L" => (p4Q2PZ37AVH_leftFrame a b c p j k l t)
local notation "M" => (p4Q2PZ37AVH_rightFrame a b c p j k l t)

theorem p4Q2PZ37AVJ_left_complete :
    p4Q2PZ37AVJ_generated a b c d q m t s L = Sp n q s Z :=
  p4Q2PZ37AVJ_generated_complete a b c d q j k l m t s L
    (p4Q2PZ37AVH_left_gram a b c p j k l t)
    (p4Q2PZ37AVH_left_project a b c p j k l t)

theorem p4Q2PZ37AVJ_right_complete :
    p4Q2PZ37AVJ_generated a b c d q m t s M = Sp n q s Z :=
  p4Q2PZ37AVJ_generated_complete a b c d q j k l m t s M
    (p4Q2PZ37AVH_right_gram a b c p j k l t)
    (p4Q2PZ37AVH_right_project a b c p j k l t)

theorem p4Q2PZ37AVJ_left_right_generated :
    p4Q2PZ37AVJ_generated a b c d q m t s L =
      p4Q2PZ37AVJ_generated a b c d q m t s M :=
  (p4Q2PZ37AVJ_left_complete a b c d q j k l m t s).trans
    (p4Q2PZ37AVJ_right_complete a b c d q j k l m t s).symm
end Genuine

section Synthesis
variable {n N : ℕ} {I K' : Type} [Fintype I] [Fintype K'] [DecidableEq K']

def p4Q2PZ37AVJ_contextMatrix (T : (Word n → ℝ) →ₗ[ℝ] (Word N → ℝ))
    (L : Matrix (Word n) I ℝ) : Matrix (Word N) I ℝ :=
  fun w i => T (fun x => L x i) w

theorem p4Q2PZ37AVJ_context_transport
    (T : (Word n → ℝ) →ₗ[ℝ] (Word N → ℝ))
    (L : Matrix (Word n) I ℝ) (M : Matrix (Word n) K' ℝ)
    (hp : L*L.transpose=M*M.transpose) (hg : M.transpose*M=1) :
    p4Q2PZ37AVJ_contextMatrix T L * O L M = p4Q2PZ37AVJ_contextMatrix T M := by
  ext w j
  have h := congrFun (p4Q2PZ37AVI_context_column L M hp hg T j) w
  rw [Finset.sum_apply] at h
  change (∑ i : I,T (fun x => L x i) w * O L M i j) = T (fun x => M x j) w
  simpa only [Pi.smul_apply,smul_eq_mul,mul_comm] using h.symm

theorem p4Q2PZ37AVJ_context_gram
    (T : (Word n → ℝ) →ₗ[ℝ] (Word N → ℝ))
    (L : Matrix (Word n) I ℝ) (M : Matrix (Word n) K' ℝ)
    (hp : L*L.transpose=M*M.transpose) (hg : M.transpose*M=1) :
    (p4Q2PZ37AVJ_contextMatrix T M).transpose*p4Q2PZ37AVJ_contextMatrix T M =
      (O L M).transpose*((p4Q2PZ37AVJ_contextMatrix T L).transpose*
        p4Q2PZ37AVJ_contextMatrix T L)*O L M := by
  rw [← p4Q2PZ37AVJ_context_transport T L M hp hg,Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]
end Synthesis

section ActualSewing
variable (a b c d q : ℕ)
local notation "p" => (a+b+c)
local notation "n" => (a+b+c+d)

/-- Flattened synthesis in an actual external trivalent context. -/
def p4Q2PZ37AVJ_context (B : AVJMat n q) : (Word (p+p) → ℝ) →ₗ[ℝ] (Word (n+q) → ℝ) :=
  (Flat n q).toLinearMap.comp ((p4Q2PZ37AVI_sewLinear (a+b) c d p q B).comp
    (Flat p p).symm.toLinearMap)

variable (j k l t : ℕ)
local notation "L" => (p4Q2PZ37AVH_leftFrame a b c p j k l t)
local notation "M" => (p4Q2PZ37AVH_rightFrame a b c p j k l t)
local notation "F" => (p4Q2PZ37AVH_recoupling a b c p j k l t)

theorem p4Q2PZ37AVJ_sewn_transport (B : AVJMat n q) :
    p4Q2PZ37AVJ_contextMatrix (p4Q2PZ37AVJ_context a b c d q B) L * F =
      p4Q2PZ37AVJ_contextMatrix (p4Q2PZ37AVJ_context a b c d q B) M :=
  p4Q2PZ37AVJ_context_transport _ L M
    (p4Q2PZ37AVH_left_right_project a b c p j k l t)
    (p4Q2PZ37AVH_right_gram a b c p j k l t)

theorem p4Q2PZ37AVJ_sewn_gram (B : AVJMat n q) :
    let X := p4Q2PZ37AVJ_contextMatrix (p4Q2PZ37AVJ_context a b c d q B) L
    let Y := p4Q2PZ37AVJ_contextMatrix (p4Q2PZ37AVJ_context a b c d q B) M
    Y.transpose*Y=(F).transpose*(X.transpose*X)*F :=
  p4Q2PZ37AVJ_context_gram _ L M
    (p4Q2PZ37AVH_left_right_project a b c p j k l t)
    (p4Q2PZ37AVH_right_gram a b c p j k l t)
end ActualSewing

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVJ_triple_inter
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVJ_triple_idem
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVJ_triple_source
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVJ_triple_target
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVJ_triple_mem
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVJ_sector
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVJ_input_idem
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVJ_input_inter
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVJ_sector_inter
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVJ_sector_idem
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVJ_sew
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVJ_sew_formula
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVJ_sew_mem
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVJ_sector_factor
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVJ_column
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVJ_frame_expand
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVJ_column_mem
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVJ_local_expand
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVJ_generated
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVJ_sew_outer_span
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVJ_generated_complete
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVJ_left_complete
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVJ_right_complete
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVJ_left_right_generated
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVJ_contextMatrix
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVJ_context_transport
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVJ_context_gram
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVJ_context
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVJ_sewn_transport
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVJ_sewn_gram
