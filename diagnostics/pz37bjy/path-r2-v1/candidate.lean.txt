import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonVariationalDetectionV1_PZ37BJX
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Tactic.Module
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.LinearAlgebra.Quotient.Basic
import MGAP4D.MathlibAnalytic.NormalizedCompactHaarInversion
import MGAP4D.MathlibAnalytic.SpecialUnitaryWilsonPlaquetteEnergyInversion
import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2ThreeModeKrylovAdjacentPairHaarQuaternionOrbitComplexV5_PZ35D3
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Topology.UniformSpace.Dini
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.Pi

namespace MGAP4D.MathlibAnalytic
open MeasureTheory ProbabilityTheory InformationTheory Filter Set
open scoped ComplexOrder Classical BigOperators Topology ENNReal ProbabilityTheory InnerProductSpace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 600000

set_option maxRecDepth 6000

theorem p4Q2PZ37BJY_entropy (x y : ℝ) :
    0 ≤ Real.exp y - Real.exp x - (y-x)*Real.exp x ∧
    Real.exp x ≤ 2*Real.exp y + 2*(Real.exp y - Real.exp x - (y-x)*Real.exp x) := by
  have h : Real.exp y = Real.exp (y-x) * Real.exp x := by
    rw [← Real.exp_add,sub_add_cancel]
  have half : Real.exp (y-x) = Real.exp ((y-x)/2)^2 := by
    rw [sq,← Real.exp_add]
    congr 1
    ring
  have e : 3+2*(y-x) ≤ 4*Real.exp (y-x) := by
    rw [half]
    linarith only [sq_nonneg (2*Real.exp ((y-x)/2)-1),Real.add_one_le_exp ((y-x)/2)]
  constructor
  · linarith only [h,mul_le_mul_of_nonneg_right (Real.add_one_le_exp (y-x)) (Real.exp_pos x).le]
  · linarith only [h,mul_le_mul_of_nonneg_right e (Real.exp_pos x).le]

theorem p4Q2PZ37BJY_corners (x a b c d u v w z p A : ℝ)
    (budget : 4*x - (a+b+c+d) ≤ 1/18)
    (hp : 0 ≤ p) (cap : p ≤ A) (diff : 16*p = (u-v-w+z)^2) :
    2*p*Real.exp x + (4*A*(4-1/18))*Real.exp x ≤
      (u^2+4*A)*Real.exp a + (v^2+4*A)*Real.exp b +
      (w^2+4*A)*Real.exp c + (z^2+4*A)*Real.exp d := by
  let D := Real.exp a + Real.exp b + Real.exp c + Real.exp d - (4-1/18)*Real.exp x
  obtain ⟨a0,a1⟩ := p4Q2PZ37BJY_entropy x a
  obtain ⟨b0,b1⟩ := p4Q2PZ37BJY_entropy x b
  obtain ⟨c0,c1⟩ := p4Q2PZ37BJY_entropy x c
  obtain ⟨d0,d1⟩ := p4Q2PZ37BJY_entropy x d
  have t := mul_le_mul_of_nonneg_right budget (Real.exp_pos x).le
  have hd : 0 ≤ D := by unfold D; linarith only [a0,b0,c0,d0,t]
  let r := Real.exp x - 2*D
  have ra : r ≤ 2*Real.exp a := by unfold r D; linarith only [a1,b0,c0,d0,t]
  have rb : r ≤ 2*Real.exp b := by unfold r D; linarith only [b1,a0,c0,d0,t]
  have rc : r ≤ 2*Real.exp c := by unfold r D; linarith only [c1,a0,b0,d0,t]
  have rd : r ≤ 2*Real.exp d := by unfold r D; linarith only [d1,a0,b0,c0,t]
  have cs : 4*p ≤ u^2+v^2+w^2+z^2 := by
    linarith only [diff,sq_nonneg (u+v),sq_nonneg (w+z),sq_nonneg (u-v+w-z)]
  have m : 2*p*r ≤ u^2*Real.exp a + v^2*Real.exp b + w^2*Real.exp c + z^2*Real.exp d := by
    rcases le_total 0 r with h|h
    · linarith only [mul_le_mul_of_nonneg_right cs h,mul_le_mul_of_nonneg_left ra (sq_nonneg u),
        mul_le_mul_of_nonneg_left rb (sq_nonneg v),mul_le_mul_of_nonneg_left rc (sq_nonneg w),
        mul_le_mul_of_nonneg_left rd (sq_nonneg z)]
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 2*p) h).trans (by positivity)
  have n := mul_le_mul_of_nonneg_right cap hd
  unfold r D at m
  unfold D at n
  linarith only [m,n]

local notation "G" => Matrix.specialUnitaryGroup (Fin 2) ℂ
local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2
local instance : IsProbabilityMeasure (normalizedCompactHaar G) :=
  normalizedCompactHaar_isProbabilityMeasure G
local notation "DH" => (normalizedCompactHaar G)
local notation "DP" => (Measure.prod DH DH)
local notation "chi" => p4Q2PZ35C_originalOneLinkCharacter
local notation "QY" => (fun i : Fin 3 => p4Q2PZ35B_quaternionFamily (Fin.succ i))
local notation "PY" => (fun (u : Fin 5 → G) (x : G) => ∑ k, chi (x*u k))
local notation "LY" => (fun (u v : Fin 5 → G) (b : ℝ) (p : G × G) =>
  b*(chi (Prod.fst p*Prod.snd p) + PY u (Prod.fst p) + PY v (Prod.snd p)))
local notation "FY" => (fun (q : ℝ) (f g : G → ℝ) (p : G × G) =>
  q*chi (Prod.fst p*Prod.snd p) + f (Prod.fst p) + g (Prod.snd p))
local notation "ZY" => (fun (i j : Fin 3) (p : G × G) =>
  chi (Prod.snd p*(QY i*Prod.fst p)*QY j))


theorem p4Q2PZ37BJY_cyc (a b : G) : chi (a*b) = chi (b*a) := by
  simpa only [mul_assoc,mul_inv_cancel,one_mul,mul_one] using (p4Q2PZ37BCO_character (b*a) a).2

theorem p4Q2PZ37BJY_frame (p : G × G) : 2 ≤ ∑ i : Fin 3, ∑ j : Fin 3, (ZY i j p)^2 := by
  have h (i : Fin 3) : (∑ j : Fin 3, (ZY i j p)^2) = 1-chi (p.1*p.2*QY i)^2 := by
    have e : chi (p.2*(QY i*p.1)) = chi (p.1*p.2*QY i) := by
      rw [← mul_assoc,p4Q2PZ37BJY_cyc (p.2*QY i),mul_assoc]
    exact (p4Q2PZ37BHA_frame (p.2*(QY i*p.1))).symm.trans (by rw [e])
  have e : (∑ i : Fin 3, chi (p.1*p.2*QY i)^2) = 1-chi (p.1*p.2)^2 :=
    (p4Q2PZ37BHA_frame (p.1*p.2)).symm
  rw [Fin.sum_univ_three,h,h,h]
  rw [Fin.sum_univ_three] at e
  linarith only [e,sq_nonneg (chi (p.1*p.2))]

theorem p4Q2PZ37BJY_action (x y : G) (i j : Fin 3) (c s t : ℝ)
    (A B : G → G)
    (ea : ∀ m n, chi (A m*n) = c*chi (m*n)+s*chi (m*n*QY i))
    (eb : ∀ m n, chi (B m*n) = c*chi (m*n)+t*chi (m*n*QY j)) :
    chi (A x*B y) = c^2*chi (x*y)+c*t*chi (y*x*QY j)+
      s*c*chi (y*(QY i*x))+s*t*ZY i j (x,y) := by
  have e : chi (x*B y*QY i) = chi (B y*(QY i*x)) := by
    rw [mul_assoc,p4Q2PZ37BJY_cyc x, mul_assoc]
  rw [ea,e,p4Q2PZ37BJY_cyc x (B y),eb,eb,p4Q2PZ37BJY_cyc y x]
  ring

theorem p4Q2PZ37BJY_pair (u : Fin 5 → G) (x : G) (i : Fin 3) (c s : ℝ)
    (A B : G → G)
    (ea : ∀ m n, chi (A m*n) = c*chi (m*n)+s*chi (m*n*QY i))
    (eb : ∀ m n, chi (B m*n) = c*chi (m*n)+ -s*chi (m*n*QY i)) :
    PY u (A x) + PY u (B x) = 2*c*PY u x ∧ |PY u x| ≤ 5 := by
  constructor
  · rw [← Finset.sum_add_distrib,Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ea,eb]
    ring
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _k : Fin 5, (1 : ℝ) := Finset.sum_le_sum fun _ _ => p4Q2PZ37AWJ_char_abs _
      _ = 5 := by norm_num

theorem p4Q2PZ37BJY_budget (b c x y z : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 5)
    (hz : |z| ≤ 5) (hc : 0 ≤ c) (hu : c ≤ 1) (sc : 864*|b| *(1-c) ≤ 1) :
    4*(b*(x+y+z)) - b*(4*c^2*x+4*c*y+4*c*z) ≤ 1/18 := by
  have t : |(1+c)*x+y+z| ≤ 12 := by
    have e : |(1+c)*x| ≤ 2 := by
      rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 1+c)]
      exact (mul_le_of_le_one_right (by positivity : 0 ≤ 1+c) hx).trans (by linarith)
    exact (abs_add_le _ _).trans (by linarith only [abs_add_le ((1+c)*x) y,e,hy,hz])
  rw [show 4*(b*(x+y+z)) - b*(4*c^2*x+4*c*y+4*c*z) =
    4*b*(1-c)*((1+c)*x+y+z) by ring]
  apply le_trans (le_abs_self _)
  rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hu),abs_of_pos (by norm_num : (0:ℝ)<4)]
  exact (mul_le_mul_of_nonneg_left t (mul_nonneg (by positivity : 0 ≤ (4:ℝ)*|b|) (sub_nonneg.mpr hu))).trans
    (by linarith only [sc])

theorem p4Q2PZ37BJY_turn (u v : Fin 5 → G) (b q : ℝ) (f g : G → ℝ)
    (i j : Fin 3) (c s : ℝ) (hc : 0 ≤ c) (hu : c ≤ 1) (sc : 864*|b| *(1-c) ≤ 1)
    (unit : c^2+s^2=1) :
    ∃ A B C D : G × G → G × G, MeasurePreserving A DP DP ∧ MeasurePreserving B DP DP ∧
      MeasurePreserving C DP DP ∧ MeasurePreserving D DP DP ∧
      ∀ p, (4*LY u v b p - (LY u v b (A p)+LY u v b (B p)+LY u v b (C p)+LY u v b (D p)) ≤ 1/18) ∧
        (FY q f g (A p)-FY q f g (B p)-FY q f g (C p)+FY q f g (D p) =
          4*s^2*q*ZY i j p) := by
  have neg : c^2+(-s)^2=1 := by rw [neg_sq,unit]
  obtain ⟨a,ha,ea⟩ := p4Q2PZ37BIB_turn i c s unit
  obtain ⟨d,hd,ed⟩ := p4Q2PZ37BIB_turn i c (-s) neg
  obtain ⟨r,hr,er⟩ := p4Q2PZ37BIB_turn j c s unit
  obtain ⟨t,ht,et⟩ := p4Q2PZ37BIB_turn j c (-s) neg
  have mp (m n : G → G) (hm : MeasurePreserving m DH DH) (hn : MeasurePreserving n DH DH) :
      MeasurePreserving (Prod.map m n) DP DP := by
    refine ⟨hm.measurable.prodMap hn.measurable,?_⟩
    rw [← Measure.map_prod_map _ _ hm.measurable hn.measurable,hm.map_eq,hn.map_eq]
  refine ⟨_,_,_,_,mp a r ha hr,mp a t ha ht,mp d r hd hr,mp d t hd ht,?_⟩
  rintro ⟨x,y⟩
  obtain ⟨px,bx⟩ := p4Q2PZ37BJY_pair u x i c s a d ea ed
  obtain ⟨py,byy⟩ := p4Q2PZ37BJY_pair v y j c s r t er et
  have bound := p4Q2PZ37BJY_budget b c (chi (x*y)) (PY u x) (PY v y)
    (p4Q2PZ37AWJ_char_abs _) bx byy hc hu sc
  dsimp only [Prod.map]
  rw [p4Q2PZ37BJY_action x y i j c s s a r ea er,
      p4Q2PZ37BJY_action x y i j c s (-s) a t ea et,
      p4Q2PZ37BJY_action x y i j c (-s) s d r ed er,
      p4Q2PZ37BJY_action x y i j c (-s) (-s) d t ed et]
  constructor
  · linarith only [bound,congrArg (fun l : ℝ => 2*b*l) px,congrArg (fun l : ℝ => 2*b*l) py]
  · ring

theorem p4Q2PZ37BJY_average (L F z : G × G → ℝ)
    (cl : Continuous L) (cf : Continuous F) (cz : Continuous z)
    (hz : ∀ p, |z p| ≤ 1) (r : ℝ)
    (A B C D : G × G → G × G) (ha : MeasurePreserving A DP DP)
    (hb : MeasurePreserving B DP DP) (hc : MeasurePreserving C DP DP)
    (hd : MeasurePreserving D DP DP)
    (shift : ∀ p, (4*L p - (L (A p)+L (B p)+L (C p)+L (D p)) ≤ 1/18) ∧
      (F (A p)-F (B p)-F (C p)+F (D p) = 4*r*z p)) :
    (∫ p, r^2*(z p)^2*Real.exp (L p) ∂DP) ≤
      2*(∫ p, (F p)^2*Real.exp (L p) ∂DP) + r^2/9*(∫ p, Real.exp (L p) ∂DP) := by
  let w := fun p => Real.exp (L p)
  let P := fun p => r^2*(z p)^2*w p
  let J := fun p => (F p)^2*w p + (4*r^2)*w p
  have cw : Continuous w := cl.rexp
  have cp : Continuous P := (continuous_const.mul (cz.pow 2)).mul cw
  have cm : Continuous (fun p => (F p)^2*w p) := (cf.pow 2).mul cw
  have cj : Continuous J := cm.add (continuous_const.mul cw)
  have it := cj.integrable_of_hasCompactSupport (μ := DP) (HasCompactSupport.of_compactSpace _)
  have ip := cp.integrable_of_hasCompactSupport (μ := DP) (HasCompactSupport.of_compactSpace _)
  have iw := cw.integrable_of_hasCompactSupport (μ := DP) (HasCompactSupport.of_compactSpace _)
  have im : Integrable (fun p => (F p)^2*w p) DP := cm.integrable_of_hasCompactSupport (μ := DP) (HasCompactSupport.of_compactSpace _)
  have aux (T : G × G → G × G) (ht : MeasurePreserving T DP DP) :
      Integrable (fun x => J (T x)) DP ∧ (∫ x, J (T x) ∂DP) = ∫ x, J x ∂DP := by
    have e := integral_map_of_stronglyMeasurable (μ := DP) ht.measurable cj.stronglyMeasurable
    rw [ht.map_eq] at e
    have h : Integrable J (Measure.map T DP) := by rw [ht.map_eq]; exact it
    exact ⟨(integrable_map_measure cj.aestronglyMeasurable ht.measurable.aemeasurable).mp h,e.symm⟩
  obtain ⟨ia,ea⟩ := aux A ha
  obtain ⟨ib,eb⟩ := aux B hb
  obtain ⟨ic,ec⟩ := aux C hc
  obtain ⟨id',ed⟩ := aux D hd
  have iab : Integrable (fun p => J (A p)+J (B p)) DP := ia.add ib
  have iabc : Integrable (fun p => J (A p)+J (B p)+J (C p)) DP := iab.add ic
  have est : (∫ p, 2*P p + (4*r^2*(4-1/18))*w p ∂DP) ≤
      ∫ p, J (A p)+J (B p)+J (C p)+J (D p) ∂DP := by
    refine integral_mono ((ip.const_mul _).add (iw.const_mul _)) (iabc.add id') ?_
    intro p
    have cap : r^2*(z p)^2 ≤ r^2 := by
      have e := pow_le_pow_left₀ (abs_nonneg _) (hz p) 2
      rw [sq_abs,one_pow] at e
      exact mul_le_of_le_one_right (sq_nonneg _) e
    have e := p4Q2PZ37BJY_corners (L p) (L (A p)) (L (B p)) (L (C p)) (L (D p))
      (F (A p)) (F (B p)) (F (C p)) (F (D p)) (r^2*(z p)^2) (r^2) (shift p).1
      (by positivity) cap (by rw [(shift p).2]; ring)
    change 2*P p + (4*r^2*(4-1/18))*w p ≤ J (A p)+J (B p)+J (C p)+J (D p)
    unfold P J w
    linarith only [e]
  rw [integral_add (ip.const_mul _) (iw.const_mul _),integral_const_mul,integral_const_mul,
      integral_add iabc id',integral_add iab ic,integral_add ia ib,ea,eb,ec,ed] at est
  unfold J at est
  rw [integral_add im (iw.const_mul _),integral_const_mul] at est
  change (∫ p, P p ∂DP) ≤ 2*(∫ p, (F p)^2*w p ∂DP) + r^2/9*(∫ p, w p ∂DP)
  linarith only [est]

theorem p4Q2PZ37BJY_nine (w : G × G → ℝ) (cw : Continuous w) (hw : ∀ x, 0 ≤ w x)
    (r M : ℝ) (h : ∀ i j : Fin 3, (∫ p, r^2*(ZY i j p)^2*w p ∂DP) ≤
      2*M + r^2/9*(∫ p, w p ∂DP)) :
    r^2*(∫ p, w p ∂DP) ≤ 18*M := by
  let f := fun (i j : Fin 3) (p : G × G) => r^2*(ZY i j p)^2*w p
  have cf (i j) : Continuous (f i j) := by
    have c : Continuous (ZY i j) := p4Q2PZ37AWJ_char_cont.comp
      ((continuous_snd.mul (continuous_const.mul continuous_fst)).mul continuous_const)
    exact (continuous_const.mul (c.pow 2)).mul cw
  have cs (i) : Continuous (fun p => ∑ j, f i j p) :=
    continuous_finset_sum _ fun j _ => cf i j
  have ct : Continuous (fun p => ∑ i, ∑ j, f i j p) :=
    continuous_finset_sum _ fun i _ => cs i
  have iw := cw.integrable_of_hasCompactSupport (μ := DP) (HasCompactSupport.of_compactSpace _)
  have it := ct.integrable_of_hasCompactSupport (μ := DP) (HasCompactSupport.of_compactSpace _)
  have low : (∫ p, (2*r^2)*w p ∂DP) ≤ ∫ p, ∑ i, ∑ j, f i j p ∂DP := by
    refine integral_mono (iw.const_mul _) it ?_
    intro p
    change (2*r^2)*w p ≤ ∑ i, ∑ j, f i j p
    have h0 := mul_le_mul_of_nonneg_right (p4Q2PZ37BJY_frame p)
      (mul_nonneg (sq_nonneg r) (hw p))
    simp only [Fin.sum_univ_three, f] at h0 ⊢
    linarith only [h0]
  have row (i : Fin 3) : (∫ p, ∑ j, f i j p ∂DP) ≤
      ∑ _j : Fin 3, (2*M+r^2/9*(∫ p, w p ∂DP)) := by
    rw [integral_finset_sum _ (fun j _ => (cf i j).integrable_of_hasCompactSupport
      (μ := DP) (HasCompactSupport.of_compactSpace _))]
    exact Finset.sum_le_sum fun j _ => h i j
  rw [integral_const_mul,integral_finset_sum _ (fun i _ =>
    (cs i).integrable_of_hasCompactSupport (μ := DP) (HasCompactSupport.of_compactSpace _))] at low
  have e := low.trans (Finset.sum_le_sum (fun i _ => row i))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at e
  push_cast at e
  linarith only [e]

theorem p4Q2PZ37BJY_local (u v : Fin 5 → G) (b q : ℝ) (f g : G → ℝ)
    (cf : Continuous f) (cg : Continuous g) :
    q^2*(∫ p, Real.exp (LY u v b p) ∂DP) ≤
    18*(1+864*|b|)^2*(∫ p, (FY q f g p)^2*Real.exp (LY u v b p) ∂DP) := by
  let N := 1+864*|b|
  have hn : 1 ≤ N := by unfold N; exact le_add_of_nonneg_right (by positivity)
  have hp : 0 < N := by linarith
  let c := 1-1/N
  let s := Real.sqrt (1-c^2)
  have hc : 0 ≤ c := sub_nonneg.mpr ((div_le_iff₀ hp).mpr (by linarith))
  have hu : c ≤ 1 := sub_le_self _ (by positivity)
  have a : N*(1-c) = 1 := by unfold c; field_simp; ring
  have sc : 864*|b| *(1-c) ≤ 1 := by unfold N at a; linarith only [a,hu]
  have unit : c^2+s^2=1 := by
    unfold s
    rw [Real.sq_sqrt (by nlinarith : 0 ≤ 1-c^2)]
    ring
  have hs : 1 ≤ N*s^2 := by
    rw [show s^2 = (1-c)*(1+c) by linarith only [unit],← mul_assoc,a]
    linarith
  have cp (m : Fin 5 → G) : Continuous (PY m) :=
    continuous_finset_sum _ fun _ _ => p4Q2PZ37AWJ_char_cont.comp (continuous_id.mul continuous_const)
  have cc : Continuous (fun p : G × G => chi (p.1*p.2)) :=
    p4Q2PZ37AWJ_char_cont.comp (continuous_fst.mul continuous_snd)
  have cl : Continuous (LY u v b) :=
    continuous_const.mul ((cc.add ((cp u).comp continuous_fst)).add ((cp v).comp continuous_snd))
  have co : Continuous (FY q f g) :=
    (((continuous_const.mul cc).add (cf.comp continuous_fst)).add (cg.comp continuous_snd))
  let w := fun p => Real.exp (LY u v b p)
  let M := ∫ p, (FY q f g p)^2*w p ∂DP
  have bound : (s^2*q)^2*(∫ p, w p ∂DP) ≤ 18*M := by
    apply p4Q2PZ37BJY_nine w cl.rexp (fun _ => (Real.exp_pos _).le)
    intro i j
    obtain ⟨A,B,C,D,ha,hb,hc',hd,e⟩ := p4Q2PZ37BJY_turn u v b q f g i j c s hc hu sc unit
    have cz : Continuous (ZY i j) := p4Q2PZ37AWJ_char_cont.comp
      ((continuous_snd.mul (continuous_const.mul continuous_fst)).mul continuous_const)
    apply p4Q2PZ37BJY_average _ _ _ cl co cz (fun _ => p4Q2PZ37AWJ_char_abs _)
      (s^2*q) A B C D ha hb hc' hd
    intro p
    exact ⟨(e p).1, (e p).2.trans (by ring)⟩
  have nn : 0 ≤ ∫ p, w p ∂DP := integral_nonneg fun _ => (Real.exp_pos _).le
  have hh := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le_one hs 2)
    (mul_nonneg (sq_nonneg q) nn)
  change q^2*(∫ p, w p ∂DP) ≤ 18*N^2*M
  linarith only [hh,mul_le_mul_of_nonneg_left bound (sq_nonneg N)]

theorem p4Q2PZ37BJY_colors {ι : Type} (I : Finset ι) (color : ι → Fin 27)
    (q : ι → ℝ) (b G0 H0 : ℝ) (cost : ι → ℝ)
    (pair : ∀ i ∈ I, (q i)^2 ≤ 18*(1+864*|b|)^2*cost i)
    (variance : ∀ c, (∑ i ∈ I, if color i = c then cost i else 0) ≤ 2*(G0-H0)) :
    (∑ i ∈ I, (q i)^2) ≤ 972*(1+864*|b|)^2*(G0-H0) := by
  have total := Finset.sum_le_sum (s := Finset.univ) (fun c _ => variance c)
  rw [Finset.sum_comm] at total
  have h : (∑ i ∈ I, cost i) ≤ 27*(2*(G0-H0)) := by
    simpa [Finset.sum_const] using total
  have e := Finset.sum_le_sum pair
  rw [← Finset.mul_sum] at e
  linarith only [e,mul_le_mul_of_nonneg_left h (sq_nonneg (1+864*|b|))]

theorem p4Q2PZ37BJY_growth {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (U : E →L[ℝ] E) (a : ℝ) (ha : 0 < a)
    (V : Submodule ℝ E) (y x : E) (hx : x ∈ V)
    (normal : ∀ v ∈ V, a*⟪y,v⟫_ℝ = (1+a)*⟪x,v⟫_ℝ - ⟪U x,U v⟫_ℝ)
    (b Λ B h : ℝ) (hl : 0 < Λ) (cap : ‖y‖^2 ≤ B) (low : h ≤ ⟪y,x⟫_ℝ)
    (mass : E → ℝ) (gram : ∀ v ∈ V, ‖v‖^2 ≤ Λ*mass v)
    (floorBound : ∀ v ∈ V, mass v ≤ 972*(1+864*|b|)^2*(‖v‖^2-‖U v‖^2)) :
    h ≤ a*(972*(1+864*|b|)^2*Λ)*(B-h) := by
  let K := 972*(1+864*|b|)^2*Λ
  have hk : 0 < K := by unfold K; positivity
  have gap (v : E) (hv : v ∈ V) : ‖U v‖^2 ≤ (1-1/K)*‖v‖^2 := by
    have e : ‖v‖^2 ≤ K*(‖v‖^2-‖U v‖^2) := by
      unfold K
      linarith only [gram v hv,mul_le_mul_of_nonneg_left (floorBound v hv) hl.le]
    rw [sub_mul,one_mul,one_div,← div_eq_inv_mul,le_sub_comm,div_le_iff₀ hk]
    linarith only [e]
  have e := p4Q2PZ37BJX_obstruction U a ha V y x hx normal (1-1/K) B cap gap
    (sub_le_self _ (by positivity))
  rw [show a+1-(1-1/K) = a+1/K by ring,add_mul,one_div,← div_eq_inv_mul] at e
  have t := (div_le_iff₀ hk).mp (le_sub_iff_add_le'.mpr e)
  change h ≤ a*K*(B-h)
  linarith only [t,low,mul_le_mul_of_nonneg_left low (show 0 ≤ a*K by positivity)]

theorem p4Q2PZ37BJY_time {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (U : E →L[ℝ] E) (hn : ‖U‖ ≤ 1) (a : ℝ) (ha : 0 < a)
    (ad : U.adjoint = U) (y : E) (hy : ‖y‖ ≤ 1) (N : ℕ) (size : a*N ≤ 1) :
    let v := a • ∑ i ∈ Finset.range N, (U^(i+i)) y
    ⟪y,v⟫_ℝ = a*(∑ i ∈ Finset.range N, ‖(U^i) y‖^2) ∧
    ‖v‖ ≤ 1 ∧ ‖v‖^2-‖U v‖^2 ≤ a*2 := by
  intro v
  have b (n : ℕ) : ‖(U^n) y‖ ≤ 1 := by
    induction n with
    | zero => simpa only [pow_zero,ContinuousLinearMap.one_apply] using hy
    | succ n ih =>
      rw [pow_succ',ContinuousLinearMap.mul_apply]
      exact ((U.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hn)).trans ih
  have hv : ‖v‖ ≤ 1 := by
    unfold v
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ha]
    apply le_trans _ size
    apply mul_le_mul_of_nonneg_left _ ha.le
    refine (norm_sum_le _ _).trans ?_
    simpa using (Finset.sum_le_sum (s := Finset.range N) (fun i _ => b (i+i)))
  refine ⟨?_,hv,?_⟩
  · unfold v
    rw [real_inner_smul_right,inner_sum]
    exact congrArg (fun r : ℝ => a*r) (Finset.sum_congr rfl fun i _ =>
      (p4Q2PZ37BJW_move U ad y y i).symm.trans (real_inner_self_eq_norm_sq _))
  · have tel (n : ℕ) :
        (∑ i ∈ Finset.range n, (U^(i+i)) y) -
        (U^2) (∑ i ∈ Finset.range n, (U^(i+i)) y) = y - (U^(n+n)) y := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ,map_add,show n+1+(n+1) = 2+(n+n) by omega,
          pow_add U 2,ContinuousLinearMap.mul_apply]
        rw [add_sub_add_comm,ih]
        abel
    have dr : v - (U^2) v = a • (y - (U^(N+N)) y) := by
      unfold v
      rw [map_smul,← smul_sub,tel]
    have kd : ‖v - (U^2) v‖ ≤ a*2 := by
      rw [dr,norm_smul,Real.norm_eq_abs,abs_of_pos ha]
      exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by linarith only [hy,b (N+N)])) ha.le
    have e := (le_abs_self _).trans (abs_real_inner_le_norm v (v-(U^2) v))
    rw [inner_sub_right,real_inner_self_eq_norm_sq,(p4Q2PZ37BDH_square U ad).2.2] at e
    exact e.trans ((mul_le_of_le_one_left (norm_nonneg _) hv).trans kd)

theorem p4Q2PZ37BJY_test {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (U : E →L[ℝ] E) (hn : ‖U‖ ≤ 1) (a : ℝ) (ha : 0 < a)
    (V : Submodule ℝ E) (y x : E) (hx : x ∈ V)
    (normal : ∀ v ∈ V, a*⟪y,v⟫_ℝ = (1+a)*⟪x,v⟫_ℝ - ⟪U x,U v⟫_ℝ)
    (ad : U.adjoint = U) (hy : ‖y‖ ≤ 1) (N : ℕ) (size : a*N ≤ 1)
    (inside : ∀ i < N, (U^(i+i)) y ∈ V)
    (h : ℝ) (hh : 0 ≤ h) (hit : h ≤ a*(∑ i ∈ Finset.range N, ‖(U^i) y‖^2)) :
    h^2/3 ≤ ⟪y,x⟫_ℝ := by
  obtain ⟨e,b,d⟩ := p4Q2PZ37BJY_time U hn a ha ad y hy N size
  have hv : a • (∑ i ∈ Finset.range N, (U^(i+i)) y) ∈ V :=
    V.smul_mem a (V.sum_mem fun i hi => inside i (Finset.mem_range.mp hi))
  have t := p4Q2PZ37BJX_detect U hn a ha V y x hx normal _ hv h 1 2 (by norm_num)
    (hit.trans_eq e.symm) hh (by simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) b 2) d
  simpa only [show (1:ℝ)+2 = 3 by norm_num] using t

end
end MGAP4D.MathlibAnalytic
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJY_entropy
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJY_corners
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJY_cyc
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJY_frame
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJY_action
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJY_pair
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJY_budget
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJY_turn
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJY_average
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJY_nine
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJY_local
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJY_colors
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJY_growth
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJY_time
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJY_test
