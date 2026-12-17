import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Statements.«smoluchowski-self-similar-uniqueness»

/-!
# Positive subcritical product kernels

Local proof draft. Built on aleksmilivojevic's proof at
a829b26592eb53140157617026f213cede87ba91 (statement PR 929),
which generalizes evnsnclr's quarter-power work in PRs 428 and 452
(submitted by tgg6956g2z-bot and DataCraftsmanAU, respectively).
The transform, binomial expansion, injectivity, and dilation arguments
are adapted from those sources. The weight, signed two-mode estimate,
rational certificate, cutoff inequality and moment iteration are new here.
-/
open MeasureTheory Real Filter Function Set
namespace ProductKernels
noncomputable section

def weighted (a : ℝ) (f : ℝ → ℝ) (x : ℝ) := x ^ a * f x
def crossing (a : ℝ) (f : ℝ → ℝ) (x y : ℝ) :=
  y * weighted a f y * (∫ z in Ioi (x-y), weighted a f z)

def Profile (a M : ℝ) (f : ℝ → ℝ) : Prop :=
  (∀ᵐ x ∂volume.restrict (Ioi 0), 0 ≤ f x) ∧
  IntegrableOn (fun x => x * f x) (Ioi 0) ∧
  (∫ x in Ioi 0, x * f x) = M ∧
  (∀ r : ℝ, 0 < r → IntegrableOn (weighted a f) (Ioi r)) ∧
  (∀ᵐ x ∂volume.restrict (Ioi 0),
    IntegrableOn (crossing a f x) (Ioo 0 x) ∧
    (1-2*a)⁻¹ * x^2 * f x = ∫ y in Ioo 0 x, crossing a f x y)

def Goal : Prop :=
  ∀ a : ℝ, 0 < a → a < 1/2 → ∀ M : ℝ, 0 < M →
    ∀ f g : ℝ → ℝ, Profile a M f → Profile a M g →
      f =ᵐ[volume.restrict (Ioi 0)] g

def cap (a : ℝ) := 2*(1-5*a/6)
/-- The space used for the comparison. -/
structure Test (j : ℝ → ℝ) : Prop where
  cont : Continuous j
  int : Integrable j
  bdd : ∃ C : ℝ, ∀ t : ℝ, ‖j t‖ ≤ C

theorem Test.prod {j g : ℝ → ℝ} (hj : Test j) (hg : Test g) :
    Integrable (fun t => j t * g t) := by
  obtain ⟨C,hC⟩ := hg.bdd
  exact hj.int.mul_bdd hg.cont.aestronglyMeasurable (Eventually.of_forall hC)

theorem Test.sq {j : ℝ → ℝ} (hj : Test j) : Integrable (fun t => j t ^ 2) := by
  simpa only [pow_two] using hj.prod hj

theorem Test.sub {j g : ℝ → ℝ} (hj : Test j) (hg : Test g) : Test (fun t => j t - g t) := by
  obtain ⟨A,hA⟩ := hj.bdd
  obtain ⟨B,hB⟩ := hg.bdd
  exact ⟨hj.cont.sub hg.cont, hj.int.sub hg.int,
    A+B, fun t => (norm_sub_le _ _).trans (add_le_add (hA t) (hB t))⟩

theorem Test.shift {j : ℝ → ℝ} (hj : Test j) (v : ℝ) : Test (fun t => j (t + v)) := by
  obtain ⟨A,hA⟩ := hj.bdd
  exact ⟨hj.cont.comp (continuous_id.add continuous_const), hj.int.comp_add_right v,
    A, fun t => hA (t+v)⟩

def future (k j : ℝ → ℝ) (t : ℝ) : ℝ := ∫ v, k v * j (t+v)

/-- Cauchy-Schwarz for one shift, followed by an absolutely justified swap. -/
theorem future_bound {j k : ℝ → ℝ} (hj : Test j) (ki : Integrable k) (kn : ∀ v, 0 ≤ k v) :
    Integrable (fun t => j t * future k j t) ∧
    (∫ t, j t * future k j t) ≤ (∫ v, k v) * ∫ t, j t ^ 2 := by
  let F (t v : ℝ) := (j t * k v) * j (t+v)
  have fi : Integrable (uncurry F) (volume.prod volume) := by
    obtain ⟨A,hA⟩ := hj.bdd
    exact (hj.int.mul_prod ki).mul_bdd
      (hj.cont.comp (continuous_fst.add continuous_snd)).aestronglyMeasurable
      (Eventually.of_forall fun p : ℝ × ℝ => hA (p.1+p.2))
  have left (t : ℝ) : j t * future k j t = ∫ v, F t v := by
    unfold future F
    rw [← integral_const_mul]
    simp only [mul_assoc]
  simp_rw [left]
  refine ⟨fi.integral_prod_left, ?_⟩
  rw [integral_integral_swap fi, ← integral_mul_const]
  refine integral_mono fi.integral_prod_right (ki.mul_const _) ?_
  intro v
  have one : (∫ t, j t * j (t+v)) ≤ ∫ t, j t ^ 2 := by
    have si := (hj.shift v).sq
    have h : (∫ t, j t * j (t+v)) ≤ ∫ t, (j t ^ 2 + j (t+v) ^ 2) * (1/2) := by
      refine integral_mono (hj.prod (hj.shift v)) ((hj.sq.add si).mul_const _) ?_
      intro t
      change j t * j (t+v) ≤ (j t ^ 2 + j (t+v) ^ 2) * (1/2)
      linarith [sq_nonneg (j t - j (t+v))]
    rw [integral_mul_const, integral_add hj.sq si,
      integral_add_right_eq_self (fun t => j t ^ 2) v] at h
    linarith
  have eq : (fun t => F t v) = fun t => k v * (j t * j (t+v)) := by
    funext t
    unfold F
    ring
  change (∫ t, F t v) ≤ k v * ∫ t, j t ^ 2
  rw [eq, integral_const_mul]
  exact mul_le_mul_of_nonneg_left one (kn v)

def B (f : ℝ → ℝ) (q : ℝ) :=
  ∫ x in Ioi (0:ℝ), (1-(1+q*x)*exp (-(q*x)))*f x

def J (a : ℝ) (f : ℝ → ℝ) (t : ℝ) :=
  exp (-(3/2+a)*t) * B f (exp t)

def H (a : ℝ) (f : ℝ → ℝ) :=
  ∫ s in Ioi (0:ℝ), B f s * s ^ (-2-a)

def dilate (a r : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  r ^ (1+2*a) * f (r*x)

def residual (a v : ℝ) :=
  if 0 < v then
    let r := exp (-v)
    exp (3/2*v) * (a+(r-a)*(1-r)^(-a) - (1-a^2)*r)
  else 0

open Topology
/- The approximation and differentiation arguments are adapted
from PR 452. The integer probes here act directly on the derivative of B. -/
theorem laplace_integer_injective {f : ℝ → ℝ} (fi : IntegrableOn f (Ioi 0))
    (h : ∀ n : ℕ, (∫ x in Ioi (0:ℝ), exp (-x)^n * f x) = 0) :
    ∀ᵐ x ∂volume.restrict (Ioi 0), f x = 0 := by
  have poly (p : Polynomial ℝ) :
      IntegrableOn (fun x : ℝ => p.eval (exp (-x)) * f x) (Ioi 0) ∧
      (∫ x in Ioi (0:ℝ), p.eval (exp (-x)) * f x) = 0 := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      simp_rw [Polynomial.eval_add, add_mul]
      refine ⟨Integrable.add hp.1 hq.1, ?_⟩
      rw [integral_add hp.1 hq.1, hp.2, hq.2, add_zero]
    | monomial n a =>
      have ni : IntegrableOn (fun x : ℝ => exp (-x)^n * f x) (Ioi 0) := by
        apply Integrable.bdd_mul (c := 1) fi
          ((Real.continuous_exp.comp continuous_id.neg).pow n).aestronglyMeasurable
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        change ‖exp (-x)^n‖ ≤ 1
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact pow_le_one₀ (exp_pos _).le (exp_le_one_iff.mpr (neg_nonpos.mpr (le_of_lt hx)))
      simp_rw [Polynomial.eval_monomial, mul_assoc]
      exact ⟨Integrable.const_mul ni _, by rw [integral_const_mul, h, mul_zero]⟩
  apply ae_eq_zero_of_integral_contDiff_smul_eq_zero (Integrable.locallyIntegrable fi)
  intro g hg hs
  obtain ⟨B,hB⟩ := hs.isCompact.bddAbove
  let L := B+1
  have gz (x : ℝ) (hx : L ≤ x) : g x = 0 := by
    by_contra hn
    have h' : x ≤ B := hB (subset_tsupport g hn)
    unfold L at hx
    linarith
  let G (s : ℝ) := g (-log (max (exp (-L)) s))
  have gc : Continuous G := by
    have nn (s : ℝ) : max (exp (-L)) s ≠ 0 := ((exp_pos _).trans_le (le_max_left _ s)).ne'
    exact hg.continuous.comp ((continuous_const.max continuous_id).log nn).neg
  have eq (x : ℝ) : G (exp (-x)) = g x := by
    unfold G
    rcases le_total x L with hh|hh
    · rw [max_eq_right (exp_le_exp.mpr (neg_le_neg hh)), log_exp, neg_neg]
    · rw [max_eq_left (exp_le_exp.mpr (neg_le_neg hh)), log_exp, neg_neg,
        gz L le_rfl, gz x hh]
  obtain ⟨A,hA⟩ := hs.exists_bound_of_continuous hg.continuous
  have gi : IntegrableOn (fun x => g x * f x) (Ioi 0) :=
    Integrable.bdd_mul fi hg.continuous.aestronglyMeasurable (Eventually.of_forall hA)
  simp only [smul_eq_mul]
  apply norm_le_zero_iff.mp
  apply le_of_forall_pos_le_add
  intro ε hε
  let N := ∫ x in Ioi (0:ℝ), ‖f x‖
  have n0 : 0 ≤ N := integral_nonneg (fun _ => norm_nonneg _)
  let d := ε / (N+1)
  have dp : 0 < d := by unfold d; positivity
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn 0 1 G gc.continuousOn d dp
  have cmp : ‖∫ x in Ioi (0:ℝ), g x*f x - p.eval (exp (-x))*f x‖ ≤
      ∫ x in Ioi (0:ℝ), d*‖f x‖ := by
    refine norm_integral_le_of_norm_le ((Integrable.norm fi).const_mul d) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have lb : exp (-x) ∈ Icc (0:ℝ) 1 :=
      ⟨(exp_pos _).le, exp_le_one_iff.mpr (neg_nonpos.mpr (le_of_lt hx))⟩
    have small := hp _ lb
    rw [eq, abs_sub_comm] at small
    rw [← sub_mul, norm_mul, Real.norm_eq_abs (g x - _)]
    exact mul_le_mul_of_nonneg_right small.le (norm_nonneg _)
  rw [integral_sub gi (poly p).1, (poly p).2, sub_zero, integral_const_mul] at cmp
  have a : d*(N+1) = ε := div_mul_cancel₀ _ (by positivity)
  change _ ≤ d*N at cmp
  linarith

theorem profile_measurable {a : ℝ} {M : ℝ} {f : ℝ → ℝ} (p : Profile a M f) : AEStronglyMeasurable f (volume.restrict (Ioi (0 : ℝ))) := by
  have hf : AEStronglyMeasurable (fun x => x*f x) (volume.restrict (Ioi (0 : ℝ))) := Integrable.aestronglyMeasurable p.2.1
  have iv : Measurable (fun x : ℝ => x⁻¹) := measurable_id.inv
  refine (iv.aestronglyMeasurable.mul hf).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact inv_mul_cancel_left₀ (show 0 < x from hx).ne' _

def dB (f : ℝ → ℝ) (q x : ℝ) := q * exp (-q*x) * (x^2*f x)
def cutoff (s : ℝ) := 1 - (1+s) * exp (-s)
theorem texp {s : ℝ} (_hs : 0 ≤ s) : s * exp (-s) ≤ 1 := by
  rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
  linarith [add_one_le_exp s]

theorem dB_bound {f : ℝ → ℝ} {x q : ℝ} (hq : 0 < q) (hx : 0 < x) :
    ‖dB f q x‖ ≤ ‖x * f x‖ := by
  have t : q*x*exp (-(q*x)) ≤ 1 := texp (mul_pos hq hx).le
  have e : dB f q x = (q*x*exp (-(q*x))) * (x*f x) := by
    unfold dB
    rw [neg_mul]
    ring
  rw [e, norm_mul, Real.norm_eq_abs _, abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_left (norm_nonneg _) t

theorem dB_int {a : ℝ} {M q : ℝ} {f : ℝ → ℝ} (p : Profile a M f) (hq : 0 < q) : Integrable (dB f q) (volume.restrict (Ioi (0 : ℝ))) := by
  have m : Measurable (fun x : ℝ => q*exp (-q*x)) := by fun_prop
  have m2 : Measurable (fun x : ℝ => x^2) := by fun_prop
  apply Integrable.mono p.2.1 (m.aestronglyMeasurable.mul
    (m2.aestronglyMeasurable.mul (profile_measurable p)))
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx using dB_bound hq hx

theorem b_bounds {s : ℝ} (h : 0 ≤ s) : 0 ≤ cutoff s ∧ cutoff s ≤ s ∧ cutoff s ≤ 1 := by
  unfold cutoff
  have h1 : (1+s)*exp (-s) ≤ 1 := by
    rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
    linarith [add_one_le_exp s]
  refine ⟨by linarith, ?_, ?_⟩
  · linarith [one_sub_le_exp_neg s, mul_nonneg h (exp_pos (-s)).le]
  · linarith [mul_nonneg h (exp_pos (-s)).le, exp_pos (-s)]

theorem B_meas {a : ℝ} {M : ℝ} {f : ℝ → ℝ} (p : Profile a M f) (q : ℝ) :
    AEStronglyMeasurable (fun x => cutoff (q*x) * f x) (volume.restrict (Ioi (0 : ℝ))) := by
  have c : Continuous (fun x => cutoff (q*x)) := by unfold cutoff; fun_prop
  exact c.aestronglyMeasurable.mul (profile_measurable p)

theorem b_major {f : ℝ → ℝ} {x q d : ℝ} (h : 0 ≤ q) (hd : q ≤ d) (xp : 0 < x) :
    ‖cutoff (q*x)*f x‖ ≤ d*‖x*f x‖ := by
  obtain ⟨h0,h1,_⟩ := b_bounds (mul_nonneg h xp.le)
  rw [norm_mul, norm_mul x, Real.norm_of_nonneg h0, Real.norm_of_nonneg xp.le, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h1.trans (mul_le_mul_of_nonneg_right hd xp.le)) (norm_nonneg _)

theorem B_int {a : ℝ} {M q : ℝ} {f : ℝ → ℝ} (p : Profile a M f) (hq : 0 ≤ q) : Integrable (fun x => cutoff (q*x) * f x) (volume.restrict (Ioi (0 : ℝ))) := by
  apply Integrable.mono' ((Integrable.norm p.2.1).const_mul q) (B_meas p q)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx using b_major hq le_rfl hx

theorem B_diff {a : ℝ} {M q : ℝ} {f : ℝ → ℝ} (p : Profile a M f) (hq : 0 < q) :
    HasDerivAt (B f) (∫ x in Ioi 0, dB f q x) q := by
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun r x => cutoff (r*x)*f x) (F' := dB f) (Ioi_mem_nhds hq)
    (Eventually.of_forall (B_meas p)) (B_int p hq.le)
    (dB_int p hq).aestronglyMeasurable ?_ (Integrable.norm p.2.1) ?_).2
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx r hr using dB_bound hr hx
  · filter_upwards with x r _
    have d := (hasDerivAt_id' r).mul_const x
    unfold cutoff dB
    convert! ((((d.const_add 1).mul d.neg.exp).const_sub 1).mul_const (f x)) using 1
    simp only [Pi.neg_apply, neg_mul]
    ring

theorem J_injective {a : ℝ} {M N : ℝ} {f g : ℝ → ℝ}
    (hf : Profile a M f) (hg : Profile a N g) (eq : J a f = J a g) :
    f =ᵐ[volume.restrict (Ioi 0)] g := by
  have same (q : ℝ) (hq : 0 < q) : B f q = B g q := by
    have e := congrFun eq (log q)
    unfold J at e
    rw [exp_log hq] at e
    exact mul_left_cancel₀ (exp_pos _).ne' e
  have probe (q : ℝ) (hq : 0 < q) :
      (∫ x in Ioi 0, dB f q x) = ∫ x in Ioi 0, dB g q x := by
    have h : B f =ᶠ[𝓝 q] B g := by
      filter_upwards [Ioi_mem_nhds hq] with r hr using same r hr
    exact (B_diff hf hq).unique ((B_diff hg hq).congr_of_eventuallyEq h)
  let D := fun x => dB f 1 x - dB g 1 x
  have di : IntegrableOn D (Ioi 0) :=
    (dB_int hf one_pos).sub (dB_int hg one_pos)
  have hzero : ∀ᵐ x ∂volume.restrict (Ioi 0), D x = 0 := by
    apply laplace_integer_injective di
    intro n
    let q : ℝ := (n:ℝ)+1
    have hq : 0 < q := by unfold q; positivity
    apply mul_left_cancel₀ hq.ne'
    rw [mul_zero, ← integral_const_mul]
    have e : (fun x : ℝ => q * (exp (-x)^n * D x)) =
        fun x => dB f q x - dB g q x := by
      funext x
      unfold D dB q
      rw [show -((n:ℝ)+1)*x = (n:ℝ)*(-x)+ -1*x by ring, exp_add, exp_nat_mul]
      ring
    rw [e, integral_sub (dB_int hf hq) (dB_int hg hq), probe q hq, sub_self]
  filter_upwards [hzero, ae_restrict_mem measurableSet_Ioi] with x hx xp
  unfold D at hx
  have h := sub_eq_zero.mp hx
  change dB f 1 x = dB g 1 x at h
  unfold dB at h
  exact mul_left_cancel₀ (pow_ne_zero 2 (show 0 < x from xp).ne')
    (mul_left_cancel₀ (by positivity : (1:ℝ)*exp (-1*x) ≠ 0) h)

/-! ## Binomial coefficients and a differential identity for the partial sums -/

/-- Rising factorial divided by n!. -/
def coeff (a : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => coeff a n * (n+a) / (n+1:ℝ)

theorem coeff_bounds {a : ℝ} (ha : 0 < a) (hu : a < 1/2) (n : ℕ) :
    0 < coeff a n ∧ coeff a n ≤ 1 := by
  induction n with
  | zero => simp [coeff]
  | succ n ih =>
    rw [coeff]
    constructor
    · have := ih.1
      positivity
    · rw [div_le_iff₀ (by positivity : 0 < (n:ℝ)+1)]
      exact (mul_le_mul_of_nonneg_right ih.2 (by positivity : 0 ≤ (n:ℝ)+a)).trans (by linarith)

def binSum (a : ℝ) (n : ℕ) (x : ℝ) :=
  ∑ i ∈ Finset.range (n+1), coeff a i * x^i

theorem binDeriv (a : ℝ) (n : ℕ) (x : ℝ) (hx : x < 1) :
    HasDerivAt (fun y => (1-y)^a * binSum a n y)
      (-(1-x)^(a-1) * ((n+a) * coeff a n * x^n)) x := by
  have xp : 0 < 1-x := by linarith
  have d := ((hasDerivAt_id' x).const_sub 1).rpow_const (p := a) (Or.inl xp.ne')
  induction n with
  | zero =>
    simp only [binSum, Finset.range_one, Finset.sum_singleton, coeff,
      pow_zero, mul_one, Nat.cast_zero, zero_add]
    convert! d using 1
    ring
  | succ n ih =>
    have e : ∀ y, binSum a (n+1) y = binSum a n y + coeff a (n+1) * y^(n+1) :=
      fun y => Finset.sum_range_succ _ _
    simp only [e, mul_add]
    convert! ih.add (d.mul (((hasDerivAt_id' x).pow (n+1)).const_mul (coeff a (n+1)))) using 1
    simp only [Pi.pow_apply, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, coeff]
    rw [show (1-x)^a = (1-x)^(a-1)*(1-x) by
      rw [← rpow_add_one xp.ne', sub_add_cancel]]
    field_simp
    ring

/-! ## Convergence by the mean value theorem -/

theorem coeff_sum {a : ℝ} (ha : 0 < a) (hu : a < 1/2) {r : ℝ}
    (hr : 0 < r) (hr1 : r < 1) :
    HasSum (fun i => coeff a i * r^i) ((1-r)^(-a)) := by
  let Y := fun (n : ℕ) (x : ℝ) => (1-x)^a * binSum a n x
  let D := fun (n : ℕ) (x : ℝ) => -(1-x)^(a-1) * ((n+a) * coeff a n * x^n)
  have rp : 0 < 1-r := by linarith
  have bounds (n : ℕ) : 1 - (1-r)^(a-1)*r*(((n:ℝ)+a)*r^n) ≤ Y n r ∧ Y n r ≤ 1 := by
    have h (x : ℝ) (hx : x ∈ Icc 0 r) : HasDerivAt (Y n) (D n x) x :=
      binDeriv a n x (hx.2.trans_lt hr1)
    obtain ⟨x,hx,e⟩ := exists_hasDerivAt_eq_slope (Y n) (D n) hr
      (fun x hx => (h x hx).continuousAt.continuousWithinAt)
      (fun x hx => h x (Ioo_subset_Icc_self hx))
    have z : Y n 0 = 1 := by
      simp [Y,binSum,Finset.sum_range_succ',coeff]
    rw [sub_zero,z,eq_div_iff hr.ne'] at e
    have u := hx.1
    have v := hx.2
    have xp : 0 < 1-x := by linarith
    have c := coeff_bounds ha hu n
    have s := mul_le_mul (rpow_le_rpow_of_nonpos rp (by linarith : 1-r ≤ 1-x)
      (by linarith : a-1 ≤ 0))
      (mul_le_mul (mul_le_of_le_one_right (by positivity : 0 ≤ (n:ℝ)+a) c.2)
        (pow_le_pow_left₀ u.le v.le n) (by positivity) (by positivity))
      (mul_nonneg (mul_nonneg (by positivity) c.1.le) (by positivity)) (by positivity)
    have c0 := c.1
    have t : 0 ≤ (1-x)^(a-1) * (((n:ℝ)+a) * coeff a n * x^n) * r := by positivity
    unfold D at e
    constructor <;> linarith only [e,t,mul_le_mul_of_nonneg_right s hr.le]
  have limit : Tendsto (fun n : ℕ => ((n:ℝ)+a)*r^n) atTop (𝓝 0) := by
    have l := (tendsto_pow_const_mul_const_pow_of_lt_one 1 hr.le hr1).add
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr1).const_mul a)
    simpa only [pow_one, mul_zero, add_zero, add_mul] using l
  have y : Tendsto (fun n => Y n r) atTop (𝓝 1) := by
    have l := (limit.const_mul ((1-r)^(a-1)*r)).const_sub 1
    rw [mul_zero,sub_zero] at l
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le l tendsto_const_nhds
      (fun n => (bounds n).1) (fun n => (bounds n).2)
  rw [hasSum_iff_tendsto_nat_of_nonneg
    (fun i => mul_nonneg (coeff_bounds ha hu i).1.le (pow_nonneg hr.le i))]
  apply (tendsto_add_atTop_iff_nat 1).mp
  have h := y.const_mul ((1-r)^a)⁻¹
  simpa only [Y, binSum, inv_mul_cancel_left₀ (rpow_pos_of_pos rp a).ne',
    mul_one, rpow_neg rp.le] using h

def binTail (a : ℝ) (i : ℕ) := coeff a (i+1) - a * coeff a (i+2)

theorem tail_sum {a : ℝ} (ha : 0 < a) (hu : a < 1/2) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    HasSum (fun i => binTail a i * r^(i+2))
      (a+(r-a)*(1-r)^(-a) - (1-a^2)*r) := by
  have s := coeff_sum ha hu hr hr1
  have s₁ := (hasSum_nat_add_iff' 1).mpr s
  have s₂ := (hasSum_nat_add_iff' 2).mpr s
  convert! (s₁.mul_left r).sub (s₂.mul_left a) using 1
  · funext i
    unfold binTail
    rw [pow_succ r (i+1)]
    ring
  · norm_num [Finset.sum_range_succ,coeff]
    ring

theorem tail_id (a : ℝ) (i : ℕ) :
    binTail a i = (1-a) * (1+a/((i:ℝ)+2)) * coeff a (i+1) := by
  unfold binTail
  rw [show coeff a (i+2) = coeff a (i+1)*((↑(i+1:ℕ):ℝ)+a)/((↑(i+1:ℕ):ℝ)+1) from by rw [coeff]]
  push_cast
  rw [show (i:ℝ)+1+1 = i+2 by ring]
  field_simp
  ring

theorem tail_pos {a : ℝ} (ha : 0 < a) (hu : a < 1/2) (i : ℕ) : 0 < binTail a i := by
  rw [tail_id]
  have h : 0 < 1-a := by linarith
  have := (coeff_bounds ha hu (i+1)).1
  positivity

/-! ## Integration of the residual kernel -/

def mode (a : ℝ) (i : ℕ) :=
  (Ioi (0 : ℝ)).indicator (fun v => binTail a i * exp ((3/2-((i:ℝ)+2))*v))

theorem mode_pos {a : ℝ} (ha : 0 < a) (hu : a < 1/2) (i : ℕ) (v : ℝ) :
    0 ≤ mode a i v := by
  unfold mode
  exact indicator_nonneg (fun x _ => mul_nonneg (tail_pos ha hu _).le (exp_pos _).le) _

theorem mode_sum {a : ℝ} (ha : 0 < a) (hu : a < 1/2) (v : ℝ) :
    HasSum (fun i => mode a i v) (residual a v) := by
  by_cases h : 0 < v
  · have s := tail_sum ha hu (exp_pos (-v)) (exp_lt_one_iff.mpr (neg_lt_zero.mpr h))
    rw [residual, if_pos h]
    convert! s.mul_left (exp (3/2*v)) using 1
    funext i
    rw [mode,indicator_of_mem (mem_Ioi.mpr h),← exp_nat_mul, mul_left_comm,← exp_add]
    push_cast
    congr 2
    ring
  · simp [mode,indicator,residual,h,hasSum_zero]

theorem mode_int (a : ℝ) (i : ℕ) : Integrable (mode a i) ∧
    (∫ v, mode a i v) = binTail a i / ((i:ℝ)+2-3/2) := by
  have h : 3/2-((i:ℝ)+2) < 0 := by linarith [Nat.cast_nonneg (α := ℝ) i]
  constructor
  · exact IntegrableOn.integrable_indicator ((integrableOn_exp_mul_Ioi h 0).const_mul (binTail a i)) measurableSet_Ioi
  · rw [mode,integral_indicator measurableSet_Ioi,integral_const_mul,integral_exp_mul_Ioi h,
      mul_zero,exp_zero,← neg_sub,neg_div_neg_eq]
    ring

def cost (a : ℝ) (i : ℕ) := binTail a i / ((i:ℝ)+2-3/2)
def tailBound (a : ℝ) := cost a 2 + cost a 3 + cost a 4 + coeff a 6 * ((7+a)/(7-3/2))
def Lbound (a : ℝ) := 48/169*(a+binTail a 1) + tailBound a
def Hbound (a : ℝ) := 150/169*(a+binTail a 1) + 2*(binTail a 0-1+a^2)

set_option maxHeartbeats 2000000 in
theorem rational_bounds {a : ℝ} (ha : 0 < a) (hu : a < 1/2) :
    Lbound a ≤ 4*a/3 ∧ Hbound a ≤ 0 := by
  have hx : 0 ≤ 2*a := by positivity
  have hy : 0 ≤ 1-2*a := by linarith
  constructor
  · apply sub_nonneg.mp
    have e : 4*a/3 - Lbound a =
        7*(522307/16396380)*(2*a)*(1-2*a)^6 +
        21*(133522/2459457)*(2*a)^2*(1-2*a)^5 +
        35*(788594363/11805393600)*(2*a)^3*(1-2*a)^4 +
        35*(1629016261/23610787200)*(2*a)^4*(1-2*a)^3 +
        21*(1717546433/28332944640)*(2*a)^5*(1-2*a)^2 +
        7*(261841049/6296209920)*(2*a)^6*(1-2*a) +
        (779/64896)*(2*a)^7 := by
      norm_num [Lbound,tailBound,cost,binTail,coeff]
      ring
    rw [e]
    positivity
  · have e : -Hbound a =
        2*(1-2*a)^7 +
        7*(4169/2366)*(2*a)*(1-2*a)^6 +
        21*(10721/7098)*(2*a)^2*(1-2*a)^5 +
        35*(2113/1690)*(2*a)^3*(1-2*a)^4 +
        35*(93417/94640)*(2*a)^4*(1-2*a)^3 +
        21*(5893/8112)*(2*a)^5*(1-2*a)^2 +
        7*(8979/18928)*(2*a)^6*(1-2*a) +
        (641/2704)*(2*a)^7 := by
      norm_num [Hbound,binTail,coeff]
      ring
    apply neg_nonneg.mp
    rw [e]
    positivity

theorem cost_step {a : ℝ} (ha : 0 < a) (hu : a < 1/2) (i : ℕ) (hi : 5 ≤ i) :
    cost a i ≤ (coeff a (i+1)-coeff a (i+2)) * ((7+a)/(7-3/2)) := by
  have h : (5:ℝ) ≤ i := by exact_mod_cast hi
  have hp : 0 < (i:ℝ)+2-3/2 := by linarith
  have e : binTail a i = (coeff a (i+1)-coeff a (i+2))*((i:ℝ)+2+a) := by
    unfold binTail
    rw [show coeff a (i+2) = coeff a (i+1)*((↑(i+1:ℕ):ℝ)+a)/((↑(i+1:ℕ):ℝ)+1) from by rw [coeff]]
    push_cast
    field_simp
    ring
  have nn : 0 ≤ coeff a (i+1)-coeff a (i+2) :=
    (pos_of_mul_pos_left (e ▸ tail_pos ha hu i : 0 < (coeff a (i+1)-coeff a (i+2))*((i:ℝ)+2+a))
      (by positivity)).le
  rw [cost,e,mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ nn
  rw [div_le_div_iff₀ hp (by norm_num : (0:ℝ) < 7-3/2)]
  nlinarith

theorem partialBound {a : ℝ} (ha : 0 < a) (hu : a < 1/2) (m : ℕ) (hm : 5 ≤ m) :
    (∑ i ∈ Finset.range m, cost a i) + coeff a (m+1)*((7+a)/(7-3/2)) ≤
      cost a 0 + cost a 1 + tailBound a := by
  induction m, hm using Nat.le_induction with
  | base => simp only [Finset.sum_range_succ,Finset.sum_range_zero,tailBound]; norm_num; linarith
  | succ m hm ih =>
    rw [Finset.sum_range_succ]
    linarith only [cost_step ha hu m hm, ih]

structure Estimates (a : ℝ) : Prop where
  integrable : Integrable (residual a)
  nonneg : ∀ v, 0 ≤ residual a v
  majorant : (∫ v, residual a v) ≤ cost a 0 + cost a 1 + tailBound a

theorem proveEstimates (a : ℝ) (ha : 0 < a) (hu : a < 1/2) : Estimates a := by
  have p (i : ℕ) : 0 < cost a i :=
    div_pos (tail_pos ha hu _) (by linarith [Nat.cast_nonneg (α := ℝ) i])
  have h (m : ℕ) (hm : 5 ≤ m) :
      (∑ i ∈ Finset.range m, cost a i) ≤ cost a 0 + cost a 1 + tailBound a := by
    have hp := (coeff_bounds ha hu (m+1)).1
    have z : 0 ≤ coeff a (m+1)*((7+a)/(7-3/2)) := by positivity
    linarith only [partialBound ha hu m hm,z]
  have t : Summable (cost a) := by
    refine summable_of_sum_range_le (fun i => (p i).le) (c := cost a 0 + cost a 1 + tailBound a) ?_
    intro n
    exact (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (show n ≤ max 5 n from le_max_right _ _))
      (fun i _ _ => (p i).le)).trans (h _ (le_max_left _ _))
  have modeEq (i : ℕ) : (∫ v, mode a i v) = cost a i := (mode_int a i).2
  have z : Summable (fun i => ∫ v, ‖mode a i v‖) := by
    simp_rw [Real.norm_of_nonneg (mode_pos ha hu _ _), modeEq]
    exact t
  have e := integral_tsum_of_summable_integral_norm (fun i => (mode_int a i).1) z
  have m (v : ℝ) := (mode_sum ha hu v).tsum_eq
  simp_rw [m,modeEq] at e
  refine ⟨Integrable.of_integral_ne_zero ?_,fun v => ?_, ?_⟩
  · rw [← e]
    exact (t.tsum_pos (fun i => (p i).le) 0 (p 0)).ne'
  · rw [← m v]
    exact tsum_nonneg fun i => mode_pos ha hu i v
  · rw [← e]
    apply le_of_tendsto t.hasSum.tendsto_sum_nat
    filter_upwards [eventually_ge_atTop (5:ℕ)] with n hn using h n hn

def leftKernel (a : ℝ) := (Iic (0 : ℝ)).indicator (fun v => exp (a*v))
def past (a : ℝ) (j : ℝ → ℝ) := future (leftKernel a) j

theorem left_int {a : ℝ} (ha : 0 < a) : Integrable (leftKernel a) :=
  (integrableOn_exp_mul_Iic ha 0).integrable_indicator measurableSet_Iic

theorem Test.action {j k : ℝ → ℝ} (hj : Test j) (ki : Integrable k) (t : ℝ) :
    Integrable (fun v => k v * j (t+v)) := by
  obtain ⟨A,hA⟩ := hj.bdd
  exact ki.mul_bdd (hj.cont.comp (continuous_const.add continuous_id)).aestronglyMeasurable
    (Eventually.of_forall fun v => hA (t+v))

theorem past_formula (a t : ℝ) (j : ℝ → ℝ) :
    past a j t = exp (-a*t) * ∫ s in Iic t, exp (a*s) * j s := by
  rw [← integral_indicator measurableSet_Iic, ← integral_add_left_eq_self _ t,
    ← integral_const_mul]
  unfold past future leftKernel
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp only [indicator, mem_Iic, add_le_iff_nonpos_right]
  by_cases h : v ≤ 0
  · simp only [h, if_true]
    rw [← mul_assoc, ← exp_add]
    congr 2
    ring
  · simp [h]

theorem past_deriv {a : ℝ} {j : ℝ → ℝ} (ha : 0 < a) (hj : Test j) (t : ℝ) :
    HasDerivAt (past a j) (j t - a * past a j t) t := by
  let f := fun s => exp (a*s) * j s
  have fc : Continuous f := by unfold f; exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hj.cont
  have fi (x : ℝ) : IntegrableOn f (Iic x) := by
    obtain ⟨A,hA⟩ := hj.bdd
    exact Integrable.mul_bdd (integrableOn_exp_mul_Iic ha x) hj.cont.aestronglyMeasurable
      (Eventually.of_forall hA)
  have fi' : HasDerivAt (fun x => ∫ s in Iic x, f s) (f t) t := by
    have eq : (fun x => ∫ s in Iic x, f s) =
        fun x => (∫ s in (0:ℝ)..x, f s) + ∫ s in Iic 0, f s := by
      funext x
      exact sub_eq_iff_eq_add.mp (intervalIntegral.integral_Iic_sub_Iic (fi 0) (fi x))
    rw [eq]
    exact (intervalIntegral.integral_hasDerivAt_right (fc.intervalIntegrable 0 t)
      fc.stronglyMeasurable.stronglyMeasurableAtFilter fc.continuousAt).add_const _
  have ep : exp (-a*t) * exp (a*t) = 1 := by
    rw [← exp_add, show -a*t+a*t = 0 by ring, exp_zero]
  have form : past a j = fun x => exp (-a*x) * ∫ s in Iic x, f s :=
    funext fun x => past_formula a x j
  rw [form]
  convert! (((hasDerivAt_id' t).const_mul (-a)).exp.mul fi') using 1
  change j t - a * (exp (-a*t) * ∫ s in Iic t, f s) =
     exp (-a*t) * (-a*1) * (∫ s in Iic t, f s) + exp (-a*t) * (exp (a*t) * j t)
  rw [← mul_assoc (exp (-a*t)) (exp (a*t)), ep]
  ring

theorem past_test {a : ℝ} {j : ℝ → ℝ} (ha : 0 < a) (hj : Test j) : Test (past a j) := by
  have ki := left_int ha
  refine ⟨continuous_iff_continuousAt.mpr fun t => (past_deriv ha hj t).continuousAt, ?_, ?_⟩
  · let F (p : ℝ × ℝ) := leftKernel a p.1 * j (p.2+p.1)
    have fm : Measurable F := by
      have k : Measurable (leftKernel a) :=
        (measurable_const.mul measurable_id).exp.indicator measurableSet_Iic
      exact (k.comp measurable_fst).mul (hj.cont.measurable.comp (measurable_snd.add measurable_fst))
    have fi : Integrable F (volume.prod volume) := by
      apply (integrable_prod_iff fm.aestronglyMeasurable).mpr
      refine ⟨Eventually.of_forall fun v => (hj.int.comp_add_right v).const_mul (leftKernel a v), ?_⟩
      have eq : (fun v => ∫ t, ‖F (v,t)‖) = fun v => ‖leftKernel a v‖ * ∫ t, ‖j t‖ := by
        funext v
        unfold F
        simp only [norm_mul]
        rw [integral_const_mul, integral_add_right_eq_self (fun t => ‖j t‖) v]
      rw [eq]
      exact ki.norm.mul_const _
    exact fi.integral_prod_right
  · obtain ⟨A,hA⟩ := hj.bdd
    refine ⟨∫ v, ‖leftKernel a v‖ * A, fun t => ?_⟩
    unfold past future
    refine norm_integral_le_of_norm_le (ki.norm.mul_const A) ?_
    filter_upwards with v
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hA _) (norm_nonneg _)
theorem gamma_interval {a : ℝ} (ha : 0 < a) (hu : a < 1/2) : 7/9 < Gamma (2-a) := by
  have upper : Gamma (1+a) ≤ 1 := by
    have u := convexOn_Gamma.2 (show (1:ℝ) ∈ Ioi (0:ℝ) by norm_num)
      (show (2:ℝ) ∈ Ioi (0:ℝ) by norm_num) (show (0:ℝ) ≤ 1-a by linarith) ha.le
      (show 1-a+a=1 by ring)
    rw [smul_eq_mul, smul_eq_mul, show (1-a)*1+a*2=1+a by ring,
      smul_eq_mul,smul_eq_mul,Gamma_one,Gamma_two] at u
    linarith
  have h := Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma
    (s := 2-a) (t := 1+a) (a := 1/2) (b := 1/2)
    (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num)
  rw [show (1:ℝ)/2*(2-a)+1/2*(1+a) = 1/2+1 by ring, Gamma_add_one (by norm_num),
    Gamma_one_half_eq] at h
  have gp := Gamma_pos_of_pos (by linarith : 0 < 2-a)
  have hp := Gamma_pos_of_pos (by linarith : 0 < 1+a)
  have w := pow_le_pow_left₀ (by positivity) h 2
  rw [mul_pow,Real.sq_sqrt Real.pi_pos.le,mul_pow,← rpow_mul_natCast gp.le,
    ← rpow_mul_natCast hp.le] at w
  norm_num at w
  nlinarith [Real.pi_gt_d2]

theorem signed_energy {j P Q : ℝ → ℝ} (hj : Test j) (hp : Test P) (hq : Test Q)
    (dp : ∀ t, HasDerivAt P (j t - 3/2 * P t) t)
    (dq : ∀ t, HasDerivAt Q (j t - 1/2 * Q t) t) :
    (∫ t, j t * P t) ≤ 48/169*(∫ t, j t ^ 2) + 75/169*(∫ t, j t * Q t) ∧
      0 ≤ ∫ t, j t * Q t := by
  have jp := hj.prod hp
  have jq := hj.prod hq
  have zp := integral_eq_zero_of_hasDerivAt_of_integrable
    (f := fun t => P t ^ 2) (f' := fun t => 2*(j t*P t) - 3*P t^2)
    (fun t => by convert! (dp t).pow 2 using 1; ring)
    ((jp.const_mul _).sub (hp.sq.const_mul _)) hp.sq
  have zq := integral_eq_zero_of_hasDerivAt_of_integrable
    (f := fun t => Q t ^ 2) (f' := fun t => 2*(j t*Q t) - Q t^2)
    (fun t => by convert! (dq t).pow 2 using 1; ring)
    ((jq.const_mul _).sub hq.sq) hq.sq
  have pq := hp.prod hq
  have zm := integral_eq_zero_of_hasDerivAt_of_integrable
    (f := fun t => P t * Q t) (f' := fun t => j t*P t + j t*Q t - 2*(P t*Q t))
    (fun t => by convert! (dp t).mul (dq t) using 1; ring)
    ((jp.add jq).sub (pq.const_mul _)) pq
  rw [integral_sub (jp.const_mul _) (hp.sq.const_mul _),integral_const_mul,integral_const_mul] at zp
  rw [integral_sub (jq.const_mul _) hq.sq,integral_const_mul] at zq
  have plus {u v : ℝ → ℝ} (iu : Integrable u) (iv : Integrable v) :
      Integrable (fun x => u x + v x) := iu.add iv
  rw [integral_sub (plus jp jq) (pq.const_mul _),integral_add jp jq,integral_const_mul] at zm
  have pos : 0 ≤ ∫ t, j t^2 - 13/2*(j t*P t) + 5/2*(j t*Q t) +
      169/16*P t^2 + 25/16*Q t^2 - 65/8*(P t*Q t) := by
    apply integral_nonneg
    intro t
    change 0 ≤ j t^2 - 13/2*(j t*P t) + 5/2*(j t*Q t) +
      169/16*P t^2 + 25/16*Q t^2 - 65/8*(P t*Q t)
    linarith only [sq_nonneg (j t - 13/4*P t + 5/4*Q t)]
  have i1 := hj.sq.sub' (jp.const_mul (13/2:ℝ))
  have i2 := plus i1 (jq.const_mul (5/2:ℝ))
  have i3 := plus i2 (hp.sq.const_mul (169/16:ℝ))
  have i4 := plus i3 (hq.sq.const_mul (25/16:ℝ))
  rw [integral_sub i4 (pq.const_mul _),integral_add i3 (hq.sq.const_mul _),
      integral_add i2 (hp.sq.const_mul _),integral_add i1 (jq.const_mul _),
      integral_sub hj.sq (jp.const_mul _)] at pos
  simp only [integral_const_mul] at pos
  constructor
  · linarith only [pos,zp,zq,zm]
  · linarith [show 0 ≤ ∫ t, Q t ^ 2 from integral_nonneg fun t => sq_nonneg _]

theorem energy_swap {j k : ℝ → ℝ} (hj : Test j) (ki : Integrable k) :
    (∫ t, j t * future k j t) = ∫ v, k v * ∫ t, j t * j (t+v) := by
  let F (t v : ℝ) := (j t * k v) * j (t+v)
  have fi : Integrable (uncurry F) (volume.prod volume) := by
    obtain ⟨A,hA⟩ := hj.bdd
    exact (hj.int.mul_prod ki).mul_bdd
      (hj.cont.comp (continuous_fst.add continuous_snd)).aestronglyMeasurable
      (Eventually.of_forall fun p : ℝ × ℝ => hA (p.1+p.2))
  have left (t : ℝ) : j t * future k j t = ∫ v, F t v := by
    unfold future F
    rw [← integral_const_mul]
    simp only [mul_assoc]
  simp_rw [left]
  rw [integral_integral_swap fi]
  apply integral_congr_ae
  filter_upwards with v
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  unfold F
  ring

theorem mode_energy {j : ℝ → ℝ} (hj : Test j) (a : ℝ) (i : ℕ) {r : ℝ}
    (hr : 0 < r) (he : r = (i:ℝ)+2-3/2) :
    (∫ t, j t * future (mode a i) j t) = binTail a i * ∫ t, j t * past r j t := by
  unfold past
  rw [energy_swap hj (mode_int a i).1, energy_swap hj (left_int hr),
      ← integral_const_mul, ← integral_neg_eq_self
        (fun v => mode a i v * ∫ t, j t * j (t+v)) volume]
  apply integral_congr_ae
  filter_upwards [volume.ae_ne (0:ℝ)] with v hv
  have e : (∫ t, j t * j (t+ -v)) = ∫ t, j t * j (t+v) := by
    rw [← integral_add_right_eq_self (fun t => j t * j (t+ -v)) v]
    simp only [add_neg_cancel_right,mul_comm]
  rw [e]
  rcases lt_or_gt_of_ne hv with h|h
  · rw [mode,indicator_of_mem (mem_Ioi.mpr (neg_pos.mpr h)),
      leftKernel,indicator_of_mem (mem_Iic.mpr h.le),
      show (3/2-((i:ℝ)+2))*(-v)=r*v by rw [he]; ring]
    ring
  · rw [mode,indicator_of_notMem (show -v ∉ Ioi (0:ℝ) by simp; linarith),
      leftKernel,indicator_of_notMem (show v ∉ Iic (0:ℝ) from not_le.mpr h)]
    ring

theorem residual_energy {a : ℝ} (ha : 0 < a) (hu : a < 1/2) {j : ℝ → ℝ} (hj : Test j) :
    (∫ t, j t * future (residual a) j t) ≤
      binTail a 0*(∫ t, j t * past (1/2) j t) +
      binTail a 1*(∫ t, j t * past (3/2) j t) + tailBound a * ∫ t, j t^2 := by
  let k := fun v => residual a v - mode a 0 v - mode a 1 v
  have e := proveEstimates a ha hu
  have m0 := (mode_int a 0).1
  have m1 := (mode_int a 1).1
  have ki : Integrable k := (e.integrable.sub m0).sub m1
  have kn (v : ℝ) : 0 ≤ k v := by
    have hh := (hasSum_nat_add_iff' 2).mpr (mode_sum ha hu v)
    have h := hh.nonneg (fun i => mode_pos ha hu _ v)
    norm_num [Finset.sum_range_succ] at h
    unfold k
    linarith
  have km : (∫ v, k v) ≤ tailBound a := by
    unfold k
    rw [integral_sub (e.integrable.sub' m0) m1,integral_sub e.integrable m0,
      show (∫ v, mode a 0 v) = cost a 0 from (mode_int a 0).2,
      show (∫ v, mode a 1 v) = cost a 1 from (mode_int a 1).2]
    linarith only [e.majorant]
  have b := (future_bound hj ki kn).2.trans
    (mul_le_mul_of_nonneg_right km (integral_nonneg fun t => sq_nonneg (j t)))
  have eq : (fun t => j t * future k j t) = fun t =>
      j t * future (residual a) j t - j t * future (mode a 0) j t - j t * future (mode a 1) j t := by
    funext t
    unfold k future
    simp only [sub_mul]
    rw [integral_sub ((hj.action e.integrable t).sub' (hj.action m0 t)) (hj.action m1 t),
        integral_sub (hj.action e.integrable t) (hj.action m0 t)]
    ring
  have fi := (future_bound hj e.integrable e.nonneg).1
  have f0 := (future_bound hj m0 (mode_pos ha hu 0)).1
  have f1 := (future_bound hj m1 (mode_pos ha hu 1)).1
  rw [eq,integral_sub (fi.sub' f0) f1,integral_sub fi f0,
      mode_energy hj a 0 (by norm_num : (0:ℝ) < 1/2) (by norm_num),
      mode_energy hj a 1 (by norm_num : (0:ℝ) < 3/2) (by norm_num)] at b
  linarith only [b]

theorem comparison {a : ℝ} (ha : 0 < a) (hu : a < 1/2)
    {j P Q h w : ℝ → ℝ} (hj : Test j) (hp : Test P) (hq : Test Q)
    (p' : ∀ t, HasDerivAt P (j t - 3/2 * P t) t)
    (q' : ∀ t, HasDerivAt Q (j t - 1/2 * Q t) t)
    (pe : P = past (3/2) j) (qe : Q = past (1/2) j)
    (sys : ∀ t, Gamma (2-a) * h t = a * P t - (1-a^2) * Q t + future (residual a) j t)
    (link : ∀ t, j t = w t * h t) (hw : ∀ t, 0 ≤ w t ∧ w t ≤ cap a) :
    ∀ t, j t = 0 := by
  have gg := gamma_interval ha hu
  have e := proveEstimates a ha hu
  have fi := (future_bound hj e.integrable e.nonneg).1
  have fb := residual_energy ha hu hj
  rw [← pe, ← qe] at fb
  obtain ⟨pb,qpos⟩ := signed_energy hj hp hq p' q'
  have pi : Integrable (fun t => a*(j t * P t) - (1-a^2)*(j t * Q t)) :=
    ((hj.prod hp).const_mul _).sub ((hj.prod hq).const_mul _)
  have cp : 0 < cap a := by unfold cap; linarith
  have est : (∫ t, Gamma (2-a) * j t ^ 2) ≤
      ∫ t, cap a * ((a*(j t * P t) - (1-a^2)*(j t * Q t)) + j t * future (residual a) j t) := by
    refine integral_mono (hj.sq.const_mul _) ((pi.add fi).const_mul _) ?_
    intro t
    change Gamma (2-a) * j t ^ 2 ≤ cap a *
      ((a*(j t * P t) - (1-a^2)*(j t * Q t)) + j t * future (residual a) j t)
    rw [link t]
    have pos : 0 ≤ Gamma (2-a) := by linarith
    have b := mul_nonneg (hw t).1 (sub_nonneg.mpr (hw t).2)
    linarith only [mul_nonneg pos (mul_nonneg b (sq_nonneg (h t))),
      congrArg (fun u => cap a * w t * h t * u) (sys t)]
  rw [integral_const_mul, integral_const_mul, integral_add pi fi] at est
  intro t
  by_contra bad
  have epos : 0 < ∫ x, j x ^ 2 :=
    integral_pos_of_integrable_nonneg_nonzero (hj.cont.pow 2) hj.sq
      (fun x => sq_nonneg _) (x := t) (pow_ne_zero 2 bad)
  rw [integral_sub ((hj.prod hp).const_mul _) ((hj.prod hq).const_mul _),
    integral_const_mul,integral_const_mul] at est
  obtain ⟨lb,hb⟩ := rational_bounds ha hu
  have mpos := add_pos ha (tail_pos ha hu 1)
  have ht : a*(∫ t, j t * P t) - (1-a^2)*(∫ t, j t * Q t) +
      (∫ t, j t * future (residual a) j t) ≤ 4*a/3 * ∫ t, j t^2 := by
    unfold Lbound at lb
    unfold Hbound at hb
    linarith only [mul_le_mul_of_nonneg_left pb mpos.le,fb,
      mul_nonpos_of_nonpos_of_nonneg hb qpos,mul_le_mul_of_nonneg_right lb epos.le]
  have lt : cap a * (4*a/3) < Gamma (2-a) := by
    unfold cap
    nlinarith [mul_nonneg (show 0 ≤ 1/2-a by linarith) (show 0 ≤ 7-10*a by linarith)]
  linarith only [est, mul_lt_mul_of_pos_right lt epos,mul_le_mul_of_nonneg_left ht cp.le]

def System (a : ℝ) (j : ℝ → ℝ) : Prop :=
  Test j ∧ ∃ P Q h w : ℝ → ℝ, Test P ∧ Test Q ∧
    (∀ t, HasDerivAt P (j t - 3/2 * P t) t) ∧
    (∀ t, HasDerivAt Q (j t - 1/2 * Q t) t) ∧
    P = past (3/2) j ∧ Q = past (1/2) j ∧
    (∀ t, Gamma (2-a)*h t = a*P t - (1-a^2)*Q t + future (residual a) j t) ∧
    (∀ t, j t = w t * h t) ∧ (∀ t, 0 ≤ w t ∧ w t ≤ cap a)

structure TransformLaws (a : ℝ) : Prop where
  moment : ∀ {M f}, 0 < M → Profile a M f → 0 < H a f
  scale : ∀ {M f r}, Profile a M f → 0 < r →
    Profile a (r^(2*a-1)*M) (dilate a r f) ∧
    H a (dilate a r f) = r^(a-1)*H a f
  balance : ∀ {M N f g}, Profile a M f → Profile a N g → H a f = H a g →
    System a (fun t => J a f t - J a g t)

theorem reduction
    (laws : ∀ a : ℝ, 0 < a → a < 1/2 → TransformLaws a) : Goal := by
  intro a ha hu M hm f g hf hg
  have l := laws a ha hu
  let c := log (H a f / H a g) / (a-1)
  have rp := exp_pos c
  obtain ⟨hs, he⟩ := l.scale hg rp
  have matched : H a f = H a (dilate a (exp c) g) := by
    rw [he, Real.rpow_def_of_pos rp, log_exp,
      show c*(a-1) = log (H a f / H a g) from div_mul_cancel₀ _ (by linarith),
      exp_log (div_pos (l.moment hm hf) (l.moment hm hg)),
      div_mul_cancel₀ _ (l.moment hm hg).ne']
  obtain ⟨hj,P,Q,h,w,hp,hq,dp,dq,pe,qe,sys,link,hw⟩ := l.balance hf hs matched
  have z := comparison ha hu hj hp hq dp dq pe qe sys link hw
  have eq := J_injective hf hs (funext fun t => sub_eq_zero.mp (z t))
  have mass : M = (exp c)^(2*a-1)*M := by
    exact hf.2.2.1.symm.trans ((integral_congr_ae
      (eq.mono fun x hx => congrArg (fun y : ℝ => x*y) hx)).trans hs.2.2.1)
  have one : (exp c)^(2*a-1) = 1 := by
    apply mul_right_cancel₀ hm.ne'
    rw [one_mul]
    exact mass.symm
  rw [Real.rpow_def_of_pos rp, log_exp, Real.exp_eq_one_iff] at one
  have cz := (mul_eq_zero.mp one).resolve_right (by linarith)
  have d1 : dilate a 1 g = g := by
    funext x
    simp [dilate]
  rw [cz, exp_zero, d1] at eq
  exact eq


/-! ## From the conservative flux equation to the quadratic identity -/

def cut (α : ℝ) (f : ℝ → ℝ) (q x : ℝ) := (1-exp (q*(-x))) * weighted α f x
def U (α : ℝ) (f : ℝ → ℝ) (q : ℝ) := ∫ x in Ioi 0, cut α f q x
def logU (α : ℝ) (f : ℝ → ℝ) (t : ℝ) := exp (-α*t) * U α f (exp t)

theorem cut_integrable {α : ℝ} (ha : 0 < α) (hu : α < 1/2) {f : ℝ → ℝ} (fi : IntegrableOn (fun x => x * f x) (Ioi 0))
    {q : ℝ} (hq : 0 ≤ q) : IntegrableOn (cut α f q) (Ioi 0) := by
  let b (x : ℝ) := ((1 - exp (q*(-x))) * x^α) / x
  have bm : Measurable b := by unfold b; fun_prop (disch := intros; positivity)
  have bd : ∀ᵐ x ∂volume.restrict (Ioi 0), ‖b x‖ ≤ q+1 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have xp : 0 < x := hx
    have pos : 0 ≤ 1 - exp (q*(-x)) := sub_nonneg.mpr
      (exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hq (by linarith)))
    unfold b
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_iff₀ xp]
    rcases le_total x 1 with xu|xl
    · have s := Real.rpow_le_one xp.le xu ha.le
      have a : 1 - exp (q*(-x)) ≤ q*x := by linarith [add_one_le_exp (q*(-x))]
      linarith [mul_le_mul_of_nonneg_left s pos]
    · have s : x ^ α ≤ x := by
        simpa using Real.rpow_le_rpow_of_exponent_le xl (show α ≤ 1 by linarith)
      have a := mul_le_mul_of_nonneg_right
        (show 1 - exp (q*(-x)) ≤ 1 by linarith [exp_pos (q*(-x))])
        (Real.rpow_nonneg xp.le α)
      linarith [mul_nonneg hq xp.le]
  have bi : IntegrableOn (fun x => b x * (x*f x)) (Ioi 0) :=
    Integrable.bdd_mul fi bm.aestronglyMeasurable bd
  apply bi.congr_fun _ measurableSet_Ioi
  intro x hx
  have xp : 0 < x := hx
  simp only [cut, weighted, b]
  field_simp

theorem weight_measurable {α : ℝ} (ha : 0 < α) {M : ℝ} {f : ℝ → ℝ} (p : Profile α M f) : AEStronglyMeasurable (weighted α f) (volume.restrict (Ioi (0 : ℝ))) :=
  (Real.continuous_rpow_const ha.le).aestronglyMeasurable.mul
    (profile_measurable p)

theorem weight_nonneg {α : ℝ} {M : ℝ} {f : ℝ → ℝ} (p : Profile α M f) : ∀ᵐ x ∂(volume.restrict (Ioi (0 : ℝ))), 0 ≤ weighted α f x := by
  filter_upwards [p.1, ae_restrict_mem measurableSet_Ioi] with x hf hx
  exact mul_nonneg (rpow_nonneg (le_of_lt hx) _) hf

theorem nonneg_product {μ ν : Measure ℝ} [SFinite ν] {F : ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    (fm : AEStronglyMeasurable (uncurry F) (μ.prod ν))
    (gi : Integrable g μ)
    (sec : ∀ᵐ x ∂μ, Integrable (F x) ν ∧ (∀ᵐ y ∂ν, 0 ≤ F x y) ∧
      (∫ y, F x y ∂ν) = g x) : Integrable (uncurry F) (μ.prod ν) := by
  apply (integrable_prod_iff fm).mpr
  refine ⟨sec.mono fun _ h => h.1, gi.congr ?_⟩
  filter_upwards [sec] with x h
  rw [← h.2.2]
  exact integral_congr_ae (h.2.1.mono fun y hy => (Real.norm_of_nonneg hy).symm)

def tailMass (α : ℝ) (f : ℝ → ℝ) (s : ℝ) := ∫ z in Ioi 0, (Ioi s).indicator (weighted α f) z

theorem tailMass_eq (α : ℝ) (f : ℝ → ℝ) {s : ℝ} (hs : 0 ≤ s) :
    tailMass α f s = ∫ z in Ioi s, weighted α f z := by
  rw [tailMass, setIntegral_indicator measurableSet_Ioi, inter_eq_self_of_subset_right (Ioi_subset_Ioi hs)]

theorem tailMass_measurable {α : ℝ} (ha : 0 < α) {M : ℝ} {f : ℝ → ℝ} (p : Profile α M f) : Measurable (tailMass α f) := by
  let wm := weight_measurable ha p
  let W := wm.mk (weighted α f)
  let F (x : ℝ × ℝ) := (Ioi x.1).indicator W x.2
  have fm : Measurable F := by
    have h : Measurable W := wm.stronglyMeasurable_mk.measurable
    exact (h.comp measurable_snd).indicator (measurableSet_lt measurable_fst measurable_snd)
  have eq : tailMass α f = fun s => ∫ z in Ioi 0, F (s,z) := by
    funext s
    exact integral_congr_ae (wm.ae_eq_mk.mono fun z hz => by
      simp only [F, indicator, W, mem_Ioi, hz])
  rw [eq]
  exact fm.stronglyMeasurable.integral_prod_right'.measurable

theorem tailMass_nonneg {α : ℝ} {M : ℝ} {f : ℝ → ℝ} (p : Profile α M f) (s : ℝ) : 0 ≤ tailMass α f s := by
  apply integral_nonneg_of_ae
  filter_upwards [weight_nonneg p] with z hz
  simp only [indicator]
  split <;> first | exact hz | exact le_rfl

theorem tailMass_laplace {α : ℝ} (ha : 0 < α) (hu : α < 1/2) {M q : ℝ} {f : ℝ → ℝ} (p : Profile α M f) (hq : 0 < q) :
    (∫ s in Ioi (0:ℝ), exp (-q*s) * tailMass α f s) = q⁻¹ * U α f q := by
  let F (z s : ℝ) := (Iio z).indicator (fun x => exp (-q*x) * weighted α f z) s
  have fm : AEStronglyMeasurable (uncurry F) ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have a : Measurable (fun v : ℝ × ℝ => exp (-q * v.2)) := by fun_prop
    exact (a.aestronglyMeasurable.mul (weight_measurable ha p).comp_fst).indicator
      (measurableSet_lt measurable_snd measurable_fst)
  have ei := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hq) 0
  have left (z : ℝ) (hz : 0 < z) : (∫ s in Ioi 0, F z s) = q⁻¹ * cut α f q z := by
    unfold F cut
    rw [setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio, integral_mul_const,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hz.le,
      ← intervalIntegral.integral_Ioi_sub_Ioi ei hz.le,
      integral_exp_mul_Ioi (neg_lt_zero.mpr hq), integral_exp_mul_Ioi (neg_lt_zero.mpr hq)]
    rw [mul_zero, exp_zero, neg_mul, mul_neg]
    ring
  have fi : Integrable (uncurry F) ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    apply nonneg_product fm (Integrable.const_mul (cut_integrable ha hu p.2.1 hq.le) q⁻¹)
    filter_upwards [ae_restrict_mem measurableSet_Ioi, weight_nonneg p] with z hz hw
    refine ⟨(Integrable.mul_const ei (weighted α f z)).indicator measurableSet_Iio, ?_, left z hz⟩
    filter_upwards with s
    unfold F
    exact indicator_nonneg (fun x _ => mul_nonneg (exp_pos _).le hw) _
  calc
    _ = ∫ s in Ioi 0, ∫ z in Ioi 0, F z s := by
      apply integral_congr_ae
      filter_upwards with s
      rw [tailMass, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with z
      by_cases h : s < z <;> simp [F, indicator, h]
    _ = ∫ z in Ioi 0, ∫ s in Ioi 0, F z s := (integral_integral_swap fi).symm
    _ = _ := by
      rw [U, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz using left z hz

def dU (α : ℝ) (f : ℝ → ℝ) (q x : ℝ) := exp (-q*x) * (x * weighted α f x)

theorem integral_shift {y : ℝ} (F : ℝ → ℝ) :
    (∫ x in Ioi y, F x) = ∫ s in Ioi 0, F (y+s) := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_add_left_eq_self _ y,
    ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  simp [indicator]

/-- The flux equation gives the normalized derivative of B as U times its derivative. -/
theorem flux_laplace {α : ℝ} (ha : 0 < α) (hu : α < 1/2) {M q : ℝ} {f : ℝ → ℝ} (p : Profile α M f) (hq : 0 < q) :
    (1-2*α)⁻¹ * (∫ x in Ioi 0, dB f q x) = (∫ y in Ioi 0, dU α f q y) * U α f q := by
  let F (x y : ℝ) := (Iio x).indicator
    (fun z => q*exp (-q*x) * (z * weighted α f z * tailMass α f (x-z))) y
  have fm : AEStronglyMeasurable (uncurry F) ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have a : Measurable (fun v : ℝ × ℝ => q*exp (-q*v.1)) := by fun_prop
    have b : Measurable (fun v : ℝ × ℝ => tailMass α f (v.1-v.2)) :=
      (tailMass_measurable ha p).comp (measurable_fst.sub measurable_snd)
    exact (a.aestronglyMeasurable.mul
      ((measurable_snd.aestronglyMeasurable.mul (weight_measurable ha p).comp_snd).mul
        b.aestronglyMeasurable)).indicator (measurableSet_lt measurable_snd measurable_fst)
  have sec : ∀ᵐ x ∂(volume.restrict (Ioi (0 : ℝ))), Integrable (F x) (volume.restrict (Ioi (0 : ℝ))) ∧ (∀ᵐ y ∂(volume.restrict (Ioi (0 : ℝ))), 0 ≤ F x y) ∧
      (∫ y in Ioi 0, F x y) = (1-2*α)⁻¹ * dB f q x := by
    filter_upwards [p.2.2.2.2] with x hx
    have eq : F x = (Iio x).indicator (fun z => q*exp (-q*x) * crossing α f x z) := by
      funext y
      by_cases h : y < x
      · simp only [F, indicator, mem_Iio, h, if_true, crossing, tailMass_eq α f (sub_nonneg.mpr h.le)]
      · simp [F, indicator, h]
    refine ⟨?_, ?_, ?_⟩
    · rw [eq, integrable_indicator_iff measurableSet_Iio]
      unfold IntegrableOn
      rw [Measure.restrict_restrict measurableSet_Iio, inter_comm, Ioi_inter_Iio]
      exact Integrable.const_mul hx.1 _
    · filter_upwards [ae_restrict_mem measurableSet_Ioi, weight_nonneg p] with y hy hw
      unfold F
      rw [indicator]
      split
      · exact mul_nonneg (mul_pos hq (exp_pos _)).le
          (mul_nonneg (mul_nonneg (le_of_lt hy) hw) (tailMass_nonneg p _))
      · exact le_rfl
    · rw [eq, setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio, integral_const_mul, ← hx.2]
      unfold dB
      ring
  have fi : Integrable (uncurry F) ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) :=
    nonneg_product fm ((dB_int p hq).const_mul (1-2*α)⁻¹) sec
  rw [← integral_const_mul, ← integral_mul_const]
  calc
    _ = ∫ x in Ioi 0, ∫ y in Ioi 0, F x y :=
      integral_congr_ae (sec.mono fun _ hx => hx.2.2.symm)
    _ = ∫ y in Ioi 0, ∫ x in Ioi 0, F x y := integral_integral_swap fi
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have e : (fun x => F x y) = (Ioi y).indicator
          (fun x => q*exp (-q*x) * (y*weighted α f y*tailMass α f (x-y))) := by
        funext x
        by_cases h : y < x <;> simp [F, indicator, h]
      rw [e, setIntegral_indicator measurableSet_Ioi,
        inter_eq_self_of_subset_right (Ioi_subset_Ioi (le_of_lt hy)), integral_shift]
      have m : (fun s => q*exp (-q*(y+s)) * (y*weighted α f y*tailMass α f (y+s-y))) =
          (fun s => (q*dU α f q y) * (exp (-q*s)*tailMass α f s)) := by
        funext s
        rw [add_sub_cancel_left, mul_add, exp_add]
        unfold dU
        ring
      rw [m, integral_const_mul, tailMass_laplace ha hu p hq]
      field_simp

theorem dU_bound {α : ℝ} (ha : 0 < α) (hu : α < 1/2) {f : ℝ → ℝ} {q : ℝ} {x r : ℝ} (hq : 0 < q) (hr : q ≤ r) (hx : 0 < x) :
    ‖dU α f r x‖ ≤ (1+q⁻¹)*‖x * f x‖ := by
  have hp := Real.rpow_pos_of_pos hx α
  have e : dU α f r x = (exp (-r*x) * x^α) * (x*f x) := by
    unfold dU weighted
    ring
  have a : exp (-r*x) ≤ 1 := exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by linarith) hx.le)
  have bnd : exp (-r*x) * x ≤ q⁻¹ := by
    rw [← one_div, le_div_iff₀ hq]
    have b' := texp (mul_nonneg (hq.le.trans hr) hx.le)
    rw [← neg_mul] at b'
    linarith [mul_le_mul_of_nonneg_left hr (mul_pos (exp_pos (-r*x)) hx).le]
  rw [e, norm_mul, Real.norm_of_nonneg (mul_pos (exp_pos _) hp).le]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rcases le_total x 1 with h|h
  · have s := Real.rpow_le_one hx.le h ha.le
    linarith [mul_le_mul_of_nonneg_left s (exp_pos (-r*x)).le, inv_pos.mpr hq]
  · have s : x ^ α ≤ x := by
      simpa using Real.rpow_le_rpow_of_exponent_le h (show α ≤ 1 by linarith)
    linarith [mul_le_mul_of_nonneg_left s (exp_pos (-r*x)).le]

theorem U_diff {α : ℝ} (ha : 0 < α) (hu : α < 1/2) {M q : ℝ} {f : ℝ → ℝ} (p : Profile α M f) (hq : 0 < q) :
    HasDerivAt (U α f) (∫ x in Ioi 0, dU α f q x) q := by
  have m : Measurable (fun x : ℝ => exp (-q*x)) := by fun_prop
  have hm : AEStronglyMeasurable (dU α f q) (volume.restrict (Ioi (0 : ℝ))) :=
    m.aestronglyMeasurable.mul (measurable_id.aestronglyMeasurable.mul (weight_measurable ha p))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := cut α f) (F' := dU α f)
    (Ioi_mem_nhds (show q/2 < q by linarith)) ?_ (cut_integrable ha hu p.2.1 hq.le) hm ?_
    ((Integrable.norm p.2.1).const_mul (1+(q/2)⁻¹)) ?_).2
  · filter_upwards [Ioi_mem_nhds hq] with r hr
    exact Integrable.aestronglyMeasurable (cut_integrable ha hu p.2.1 (le_of_lt hr))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx r hr
    exact dU_bound ha hu (by positivity : 0 < q/2) (le_of_lt hr) hx
  · filter_upwards with x r _
    unfold cut dU
    convert! ((((hasDerivAt_id' r).mul_const (-x)).exp.const_sub 1).mul_const (weighted α f x)) using 1
    simp only [neg_mul, mul_neg]
    ring

theorem B_cont {α : ℝ} {M : ℝ} {f : ℝ → ℝ} (p : Profile α M f) : ContinuousOn (B f) (Ici 0) := by
  intro r hr
  refine continuousWithinAt_of_dominated (F := fun v x => cutoff (v*x)*f x)
    (Eventually.of_forall (B_meas p)) ?_ ((Integrable.norm p.2.1).const_mul (r+1)) ?_
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (lt_add_one r))] with v hv hv'
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx using b_major hv (le_of_lt hv') hx
  · filter_upwards with x
    apply Continuous.continuousWithinAt
    unfold cutoff
    fun_prop

theorem U_cont {α : ℝ} (ha : 0 < α) (hu : α < 1/2) {M : ℝ} {f : ℝ → ℝ} (p : Profile α M f) : ContinuousOn (U α f) (Ici 0) := by
  intro r hr
  have rp : 0 ≤ r := hr
  refine continuousWithinAt_of_dominated (F := cut α f) ?_ ?_
    (Integrable.norm (cut_integrable ha hu p.2.1 (q := r+1) (by linarith))) ?_
  · filter_upwards [self_mem_nhdsWithin] with v hv
    exact Integrable.aestronglyMeasurable (cut_integrable ha hu p.2.1 hv)
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (lt_add_one r))] with v hv hv'
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have xp : 0 < x := hx
    have a : 0 ≤ 1 - exp (v*(-x)) :=
      sub_nonneg.mpr (exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hv (by linarith)))
    have b' : 1 - exp (v*(-x)) ≤ 1 - exp ((r+1)*(-x)) :=
      sub_le_sub_left (exp_le_exp.mpr (mul_le_mul_of_nonpos_right (le_of_lt hv') (by linarith))) _
    unfold cut
    rw [norm_mul, norm_mul, Real.norm_of_nonneg a, Real.norm_of_nonneg (a.trans b')]
    exact mul_le_mul_of_nonneg_right b' (norm_nonneg _)
  · filter_upwards with x
    apply Continuous.continuousWithinAt
    unfold cut
    fun_prop

def D (α : ℝ) := (1-2*α)/2

theorem Dpos {α : ℝ} (hu : α < 1/2) : 0 < D α := by unfold D; linarith

theorem quadratic {α : ℝ} (ha : 0 < α) (hu : α < 1/2) {M q : ℝ} {f : ℝ → ℝ} (p : Profile α M f) (hq : 0 ≤ q) : B f q = U α f q ^ 2 * D α := by
  let F := fun r => B f r - U α f r ^ 2 * D α
  have fc : ContinuousOn F (Ici 0) :=
    (B_cont p).sub (((U_cont ha hu p).pow 2).mul_const (D α))
  have d : ∀ r ∈ interior (Ici (0:ℝ)), HasDerivWithinAt F 0 (interior (Ici 0)) r := by
    rw [interior_Ici]
    intro r hr
    apply HasDerivAt.hasDerivWithinAt
    unfold F
    convert! (B_diff p hr).sub (((U_diff ha hu p hr).pow 2).mul_const (D α)) using 1
    norm_num
    have h := congrArg (fun x => (1-2*α)*x) (flux_laplace ha hu p hr)
    rw [← mul_assoc,mul_inv_cancel₀ (by linarith : 1-2*α ≠ 0),one_mul] at h
    unfold D
    linarith only [h]
  have m : MonotoneOn F (Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _) fc d (fun _ _ => le_rfl)
  have n : AntitoneOn F (Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _) fc d (fun _ _ => le_rfl)
  have a : F 0 = F q := le_antisymm (m (by simp) hq hq) (n (by simp) hq hq)
  have z : F 0 = 0 := by simp [F, B, U, cut]
  exact sub_eq_zero.mp (a.symm.trans z)

/-! ## The scalar cutoff at the endpoint and convex interpolation -/

private theorem from_deriv {f d : ℝ → ℝ} (z : f 0 = 0)
    (fd : ∀ x, HasDerivAt f (d x) x) (hd : ∀ x, 0 ≤ x → 0 ≤ d x)
    (y : ℝ) (hy : 0 ≤ y) : 0 ≤ f y := by
  have m : MonotoneOn f (Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
      (fun x _ => (fd x).continuousAt.continuousWithinAt)
      (fun x _ => (fd x).hasDerivWithinAt)
      (fun x hx => hd x (interior_subset hx))
  simpa [z] using m (show (0 : ℝ) ∈ Ici 0 by simp) (show y ∈ Ici 0 from hy) hy

theorem exp_aux {s : ℝ} (hs : 0 ≤ s) :
    (6-2*s)*exp s ≤ 6+4*s+s^2 := by
  have h₂ (x : ℝ) (hx : 0 ≤ x) : 0 ≤ 2 - (2-2*x)*exp x := by
    apply from_deriv (f := fun t => 2 - (2-2*t)*exp t) (d := fun t => 2*t*exp t)
      (by simp) _ (fun t ht => by positivity) _ hx
    intro t
    convert! ((((hasDerivAt_id' t).const_mul 2).const_sub 2).mul (hasDerivAt_exp t)).const_sub 2 using 1
    ring
  have h₁ (x : ℝ) (hx : 0 ≤ x) : 0 ≤ 4+2*x - (4-2*x)*exp x := by
    apply from_deriv (f := fun t => 4+2*t - (4-2*t)*exp t)
      (d := fun t => 2 - (2-2*t)*exp t) (by simp) _ h₂ _ hx
    intro t
    have ht := (hasDerivAt_id' t).const_mul 2
    convert! (ht.const_add 4).sub ((ht.const_sub 4).mul (hasDerivAt_exp t)) using 1
    ring
  apply sub_nonneg.mp
  apply from_deriv (f := fun t => 6+4*t+t^2 - (6-2*t)*exp t)
    (d := fun t => 4+2*t - (4-2*t)*exp t) (by simp) _ h₁ _ hs
  intro t
  have ht := hasDerivAt_id' t
  convert! (((ht.const_mul 4).const_add 6).add (ht.pow 2)).sub
    (((ht.const_mul 2).const_sub 6).mul (hasDerivAt_exp t)) using 1
  ring

theorem half_scalar {s : ℝ} (hs : 0 < s) :
    cutoff s ≤ 7/12 * s^((1:ℝ)/2) * (1-exp (-s)) := by
  let x := s^((1:ℝ)/2)
  have xp : 0 < x := rpow_pos_of_pos hs _
  have xe : x^2 = s := by
    unfold x
    rw [← rpow_mul_natCast hs.le]; norm_num
  have z := sub_pos.mpr (one_lt_exp_iff.mpr hs)
  have lower : 0 ≤ 1-exp (-s) := sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))
  have eq : cutoff s = (1-s/(exp s-1))*(1-exp (-s)) := by
    unfold cutoff
    rw [exp_neg]
    field_simp
    ring
  rw [eq]
  apply mul_le_mul_of_nonneg_right _ lower
  change 1-s/(exp s-1) ≤ 7/12*x
  by_cases hx : 12/7 ≤ x
  · linarith [div_pos hs z]
  have h : 1-s/(exp s-1) ≤ 3*s/(6+s) := by
    field_simp
    linarith only [exp_aux hs.le]
  apply h.trans
  rw [div_le_iff₀ (by positivity : 0 < 6+s)]
  have aux : 0 ≤ (12/7-x)*(24/7-x) :=
    mul_nonneg (by linarith) (by linarith)
  rw [← xe]
  have p : 0 ≤ 7*x^2-36*x+42 := by linarith
  linarith only [mul_nonneg xp.le p]

theorem cutoff_bound {a : ℝ} (ha : 0 < a) (hu : a < 1/2) {s : ℝ} (hs : 0 < s) :
    cutoff s ≤ (1-5*a/6) * s^a * (1-exp (-s)) := by
  have z : cutoff s ≤ 1-exp (-s) := by
    unfold cutoff
    linarith [mul_pos hs (exp_pos (-s))]
  have q := half_scalar hs
  have u := mul_le_mul_of_nonneg_right q (rpow_pos_of_pos hs (-(1/2))).le
  have e : s^((1:ℝ)/2)*s^(-(1/2:ℝ)) = 1 := by
    rw [← rpow_add hs,add_neg_cancel,rpow_zero]
  have w : cutoff s * s^(-(1/2:ℝ)) ≤ 7/12*(1-exp (-s)) := by
    linarith only [u,congrArg (fun y => 7/12*(1-exp (-s))*y) e]
  have h : s^(-a) ≤ (1-2*a)*1+2*a*s^(-(1/2:ℝ)) := by
    have t := convexOn_exp.2 (mem_univ (0:ℝ)) (mem_univ (log s * (-(1/2))))
      (by linarith : 0 ≤ 1-2*a) (by linarith : 0 ≤ 2*a) (by ring)
    simp only [smul_eq_mul,mul_zero,zero_add,exp_zero] at t
    rw [rpow_def_of_pos hs,rpow_def_of_pos hs,show log s * -a = 2*a*(log s * -(1/2)) by ring]
    exact t
  have c := (b_bounds hs.le).1
  have t : cutoff s * s^(-a) ≤ (1-5*a/6)*(1-exp (-s)) := by
    linarith only [mul_le_mul_of_nonneg_left h c,
      mul_le_mul_of_nonneg_left z (by linarith : 0 ≤ 1-2*a),
      mul_le_mul_of_nonneg_left w (by linarith : 0 ≤ 2*a),mul_nonneg ha.le (c.trans z)]
  rw [rpow_neg hs.le,← div_eq_mul_inv,div_le_iff₀ (rpow_pos_of_pos hs _)] at t
  exact t.trans_eq (by ring)

/-! ## Bounds on the Laplace transform -/

theorem U_nonneg {α : ℝ} {M q : ℝ} {f : ℝ → ℝ} (p : Profile α M f) (hq : 0 ≤ q) : 0 ≤ U α f q := by
  apply integral_nonneg_of_ae
  filter_upwards [weight_nonneg p, ae_restrict_mem measurableSet_Ioi] with x hw hx
  exact mul_nonneg (sub_nonneg.mpr (exp_le_one_iff.mpr
    (mul_nonpos_of_nonneg_of_nonpos hq (neg_nonpos.mpr (le_of_lt hx))))) hw

theorem U_bound {α : ℝ} (ha : 0 < α) (hu : α < 1/2) {M q : ℝ} {f : ℝ → ℝ} (p : Profile α M f) (hq : 0 < q) : U α f q * D α ≤ (1-5*α/6) * q^α := by
  have a : B f q ≤ ((1-5*α/6) * q^α) * U α f q := by
    rw [B, U, ← integral_const_mul]
    refine integral_mono_ae (B_int p hq.le) (Integrable.const_mul (cut_integrable ha hu p.2.1 hq.le) _) ?_
    filter_upwards [p.1, ae_restrict_mem measurableSet_Ioi] with x hf hx
    have xp : 0 < x := hx
    have m := mul_le_mul_of_nonneg_right (cutoff_bound ha hu (mul_pos hq xp)) hf
    rw [Real.mul_rpow hq.le xp.le, ← mul_neg] at m
    unfold cut weighted
    unfold cutoff at m
    linarith only [m]
  rw [quadratic ha hu p hq.le] at a
  by_contra! h
  have dh := Dpos hu
  have cp : 0 < 1-5*α/6 := by linarith
  have h' : 0 < U α f q := pos_of_mul_pos_left ((show 0 < (1-5*α/6)*q^α by positivity).trans h) dh.le
  linarith only [a,mul_lt_mul_of_pos_right h h']

theorem logU_bound {α : ℝ} (ha : 0 < α) (hu : α < 1/2) {M : ℝ} {f : ℝ → ℝ}
    (p : Profile α M f) (t : ℝ) :
    0 ≤ logU α f t * D α ∧ logU α f t * D α ≤ 1-5*α/6 := by
  have h := U_bound ha hu p (exp_pos t)
  unfold logU
  refine ⟨mul_nonneg (mul_nonneg (exp_pos _).le (U_nonneg p (exp_pos _).le)) (Dpos hu).le, ?_⟩
  rw [mul_assoc]
  apply (mul_le_mul_of_nonneg_left h (exp_pos (-α*t)).le).trans
  rw [Real.rpow_def_of_pos (exp_pos _), log_exp, mul_left_comm, ← exp_add,
    show -α*t + t*α = 0 by ring,exp_zero,mul_one]

theorem U_small {α : ℝ} (ha : 0 < α) (hu : α < 1/2) {M q : ℝ} {f : ℝ → ℝ} (p : Profile α M f) (hq : 0 < q) : U α f q ≤ q^(1-α) * M := by
  have e := p.2.2.1
  rw [← e, U, ← integral_const_mul]
  refine integral_mono_ae (cut_integrable ha hu p.2.1 hq.le) (Integrable.const_mul p.2.1 _) ?_
  filter_upwards [p.1, ae_restrict_mem measurableSet_Ioi] with x hf hx
  have xp : 0 < x := hx
  have qp := mul_pos hq xp
  have a : 1-exp (-(q*x)) ≤ (q*x)^(1-α) := by
    rcases le_total (q*x) 1 with h|h
    · have b' : q*x ≤ (q*x)^(1-α) := by
        simpa using rpow_le_rpow_of_exponent_ge qp h (show 1-α ≤ 1 by linarith)
      linarith [one_sub_le_exp_neg (q*x)]
    · linarith [one_le_rpow h (by linarith : (0:ℝ) ≤ 1-α), exp_pos (-(q*x))]
  rw [Real.mul_rpow hq.le xp.le, ← mul_neg] at a
  have r : x^(1-α) * x^α = x := by
    rw [← rpow_add xp,sub_add_cancel,rpow_one]
  unfold cut weighted
  calc
    _ ≤ (q^(1-α)*x^(1-α)) * (x^α*f x) :=
      mul_le_mul_of_nonneg_right a (mul_nonneg (rpow_nonneg xp.le _) hf)
    _ = _ := by rw [mul_assoc, ← mul_assoc (x^(1-α)), r]

/-! ## Mellin integrals of the cutoff and the profile -/

theorem b_int {x : ℝ} (hx : 0 ≤ x) :
    (∫ y in Ioo 0 x, y*exp (-y)) = cutoff x := by
  have d (y : ℝ) : HasDerivAt cutoff (y*exp (-y)) y := by
    unfold cutoff
    have a := hasDerivAt_id' y
    convert! (((a.const_add 1).mul a.neg.exp).const_sub 1) using 1
    simp only [Pi.neg_apply]
    ring
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hx,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => d y)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp [cutoff]

/-- Evaluate a weighted integral of cutoff by integrating the weight on rays first. -/
theorem cutoff_swap {z : ℝ} {k g : ℝ → ℝ} (hz : 0 < z)
    (km : Measurable k) (kn : ∀ v, 0 ≤ k v) (gi : Integrable g (volume.restrict (Ioi (0 : ℝ))))
    (tail : ∀ r : ℝ, 0 < r → IntegrableOn k (Ioi (log (r/z))) ∧
        (∫ v in Ioi (log (r/z)), k v) * (r*exp (-r)) = g r) :
    (∫ v, k v * cutoff (exp v*z)) = ∫ r in Ioi 0, g r := by
  let F (r v : ℝ) := (Ioi (log (r/z))).indicator (fun s => k s * (r*exp (-r))) v
  have fm : AEStronglyMeasurable (uncurry F) ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    have a : Measurable (fun p : ℝ × ℝ => k p.2 * (p.1 * exp (-p.1))) := by fun_prop
    have m : Measurable (fun p : ℝ × ℝ => log (p.1/z)) := by fun_prop
    exact (a.indicator (measurableSet_lt m measurable_snd)).aestronglyMeasurable
  have sec : ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))), Integrable (F r) ∧ (∀ᵐ v, 0 ≤ F r v) ∧ (∫ v, F r v) = g r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    obtain ⟨ki,e⟩ := tail r hr
    have rp : 0 < r := hr
    unfold F
    refine ⟨IntegrableOn.integrable_indicator (Integrable.mul_const ki _) measurableSet_Ioi, ?_, ?_⟩
    · filter_upwards with v
      exact indicator_nonneg (fun s _ => mul_nonneg (kn s) (by positivity)) _
    · rw [integral_indicator measurableSet_Ioi, integral_mul_const, e]
  have fi := nonneg_product fm gi sec
  calc
    _ = ∫ v, ∫ r in Ioi 0, F r v := by
      apply integral_congr_ae
      filter_upwards with v
      rw [← b_int (mul_pos (exp_pos v) hz).le, ← integral_const_mul,
        ← Ioi_inter_Iio, ← setIntegral_indicator measurableSet_Iio]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have iff : log (r/z) < v ↔ r < exp v*z :=
        (log_lt_iff_lt_exp (div_pos hr hz)).trans (div_lt_iff₀ hz)
      simp only [F, indicator, mem_Ioi, mem_Iio, iff]
    _ = ∫ r in Ioi 0, ∫ v, F r v := (integral_integral_swap fi).symm
    _ = _ := integral_congr_ae (sec.mono fun _ h => h.2.2)

/-- The exact Mellin integral of the scalar cutoff. -/
theorem cutoff_mellin {z : ℝ} {p : ℝ} (hp : 0 < p) (hu : p < 2) (hz : 0 < z) :
    (∫ v, exp (-p*v) * cutoff (exp v*z)) = z^p/p * Gamma (2-p) := by
  let G (r : ℝ) := r ^ (2-p-1) * exp (-(1*r))
  have ge : (∫ r in Ioi 0, G r) = Gamma (2-p) := by
    unfold G
    rw [integral_rpow_mul_exp_neg_mul_Ioi (by linarith : 0 < 2-p) one_pos]
    simp
  have gi : Integrable G (volume.restrict (Ioi (0 : ℝ))) :=
    Integrable.of_integral_ne_zero (ge.trans_gt (Gamma_pos_of_pos (by linarith))).ne'
  rw [← ge, ← integral_const_mul]
  refine cutoff_swap (k := fun v => exp (-p*v)) hz (by fun_prop) (fun _ => (exp_pos _).le)
    (gi.const_mul _) ?_
  intro r hr
  refine ⟨integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hp) _, ?_⟩
  rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hp), mul_comm (-p), Real.exp_mul, exp_log (div_pos hr hz),
    Real.rpow_neg (div_pos hr hz).le, Real.div_rpow hr.le hz.le]
  unfold G
  rw [show 2-p-1 = 1-p by ring, Real.rpow_sub hr, Real.rpow_one, one_mul]
  have h1 := rpow_pos_of_pos hr p
  have h2 := rpow_pos_of_pos hz p
  field_simp

/-- Transfer an integral of the scalar cutoff through the density, using
whichever iterated integral is already known to be finite. -/
theorem profile_swap {α : ℝ} {M z : ℝ} {f : ℝ → ℝ} {k g : ℝ → ℝ} (p : Profile α M f) (hz : 0 < z)
    (km : Measurable k) (kn : ∀ v, 0 ≤ k v) (gp : ∀ x, 0 < x → 0 < g x)
    (row : ∀ x, 0 < x → (∫ v, k v * cutoff (exp v*(z*x))) = g x)
    (finite : Integrable (fun v => k v * B f (exp v*z)) ∨ Integrable (fun x => g x * f x) (volume.restrict (Ioi (0 : ℝ)))) :
    Integrable (fun x => g x * f x) (volume.restrict (Ioi (0 : ℝ))) ∧
    (∫ v, k v * B f (exp v*z)) = ∫ x in Ioi 0, g x * f x := by
  let F (v x : ℝ) := k v * (cutoff ((exp v*z)*x) * f x)
  have fm : AEStronglyMeasurable (uncurry F) (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have m : Measurable (fun p : ℝ × ℝ => cutoff ((exp p.1*z)*p.2)) := by unfold cutoff; fun_prop
    exact (km.comp measurable_fst).aestronglyMeasurable.mul
      (m.aestronglyMeasurable.mul (profile_measurable p).comp_snd)
  have left (v : ℝ) : (∫ x in Ioi 0, F v x) = k v * B f (exp v*z) := by
    unfold F B cutoff; rw [integral_const_mul]
  have form (x : ℝ) : (fun v => F v x) = fun v => k v * cutoff (exp v*(z*x)) * f x := by
    funext v
    unfold F
    simp only [mul_assoc]
  have right (x : ℝ) (hx : 0 < x) : (∫ v, F v x) = g x * f x := by
    rw [form, integral_mul_const, row x hx]
  have pos (v x : ℝ) (hx : 0 < x) (hf : 0 ≤ f x) : 0 ≤ F v x :=
    mul_nonneg (kn v) (mul_nonneg (b_bounds (by positivity : 0 ≤ exp v*z*x)).1 hf)
  have fi : Integrable (uncurry F) (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
    rcases finite with l|r
    · apply nonneg_product fm l
      filter_upwards with v
      refine ⟨(B_int p (by positivity : 0 ≤ exp v*z)).const_mul _, ?_, left v⟩
      filter_upwards [ae_restrict_mem measurableSet_Ioi, p.1] with x hx hf using pos v x hx hf
    · apply integrable_swap_iff.mp
      apply nonneg_product (F := fun x v => F v x) fm.prod_swap r
      filter_upwards [ae_restrict_mem measurableSet_Ioi, p.1] with x hx hf
      refine ⟨?_, Eventually.of_forall fun v => pos v x hx hf, right x hx⟩
      change Integrable (fun v => F v x)
      rw [form]
      exact (Integrable.of_integral_ne_zero ((row x hx).trans_gt (gp x hx)).ne').mul_const _
  have e : (fun x => ∫ v, F v x) =ᵐ[(volume.restrict (Ioi (0 : ℝ)))] fun x => g x * f x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx using right x hx
  refine ⟨fi.integral_prod_right.congr e, ?_⟩
  calc
    _ = ∫ v, ∫ x in Ioi 0, F v x := integral_congr_ae (Eventually.of_forall fun v => (left v).symm)
    _ = ∫ x in Ioi 0, ∫ v, F v x := integral_integral_swap fi
    _ = _ := integral_congr_ae e

theorem exp_regular {j : ℝ → ℝ} {a b c d : ℝ} (jc : Continuous j)
    (ha : 0 < a) (hb : b < 0) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (l : ∀ t : ℝ, t ≤ 0 → ‖j t‖ ≤ exp (a*t)*c)
    (r : ∀ t : ℝ, 0 ≤ t → ‖j t‖ ≤ exp (b*t)*d) : Test j := by
  refine ⟨jc, ?_, c+d, ?_⟩
  · have i : IntegrableOn j (Iic 0) := by
      apply Integrable.mono' (Integrable.mul_const (integrableOn_exp_mul_Iic ha 0) c)
        jc.aestronglyMeasurable
      filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx using l x hx
    have k : IntegrableOn j (Ioi 0) := by
      apply Integrable.mono' (Integrable.mul_const (integrableOn_exp_mul_Ioi hb 0) d)
        jc.aestronglyMeasurable
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx using r x (le_of_lt hx)
    simpa only [Iic_union_Ioi, integrableOn_univ] using i.union k
  · intro t
    rcases le_total t 0 with h|h
    · have u := exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos ha.le h)
      exact (l t h).trans ((mul_le_of_le_one_left hc u).trans (le_add_of_nonneg_right hd))
    · have u := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hb.le h)
      exact (r t h).trans ((mul_le_of_le_one_left hd u).trans (le_add_of_nonneg_left hc))

def moment (l : ℝ) (j : ℝ → ℝ) := ∫ t, exp (l*t) * j t

theorem H_log (a : ℝ) (f : ℝ → ℝ) :
    H a f = ∫ t, exp (-(1+a)*t)*B f (exp t*1) := by
  have e := integral_image_eq_integral_abs_deriv_smul (show MeasurableSet (univ : Set ℝ) from MeasurableSet.univ)
    (fun x _ => (hasDerivAt_exp x).hasDerivWithinAt)
    (fun _ _ _ _ h => exp_injective h) (fun s => B f s * s^(-2-a))
  rw [image_univ,Real.range_exp,setIntegral_univ] at e
  unfold H
  rw [e]
  apply integral_congr_ae
  filter_upwards with t
  simp only [abs_of_pos (exp_pos _), smul_eq_mul, mul_one]
  rw [Real.rpow_def_of_pos (exp_pos _),log_exp,mul_left_comm,← exp_add,
    show t+t*(-2-a) = -(1+a)*t by ring, mul_comm]

theorem moment_J (a : ℝ) (f : ℝ → ℝ) :
    moment (1/2) (J a f) = H a f := by
  rw [H_log]
  unfold moment J
  apply integral_congr_ae
  filter_upwards with v
  rw [mul_one,← mul_assoc,← exp_add]
  congr 2
  ring

/-! ## Exponential bounds and the positive matching moment -/

theorem weighted_test {a : ℝ} (ha : 0 < a) (hu : a < 1/2) {M : ℝ} {f : ℝ → ℝ}
    (p : Profile a M f) {l k C : ℝ} (hl : 2*a < l) (hk : l < 2*k)
    (small : ∀ t : ℝ, U a f (exp t) ≤ exp (k*t)*C) :
    Test (fun t => exp (-l*t)*B f (exp t)) := by
  have c : Continuous (fun t => B f (exp t)) :=
    (B_cont p).comp_continuous continuous_exp (fun t => (exp_pos t).le)
  have dp := Dpos hu
  let L := (1-5*a/6)/D a
  have large (t : ℝ) : U a f (exp t) ≤ exp (a*t)*L := by
    have h := U_bound ha hu p (exp_pos t)
    rw [Real.rpow_def_of_pos (exp_pos _),log_exp,mul_comm t] at h
    unfold L
    rw [← mul_div_assoc,le_div_iff₀ dp,mul_comm (exp (a*t))]
    exact h
  have est {u K t : ℝ} (h : U a f (exp t) ≤ exp (u*t)*K) :
      ‖exp (-l*t)*B f (exp t)‖ ≤ exp ((2*u-l)*t) * (K^2 * D a) := by
    rw [quadratic ha hu p (exp_pos t).le,Real.norm_of_nonneg (by positivity)]
    have m := pow_le_pow_left₀ (U_nonneg p (exp_pos t).le) h 2
    rw [mul_pow,← exp_nat_mul] at m
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right m dp.le) (exp_pos (-l*t)).le).trans
    rw [mul_assoc (exp _ ) (K^2),← mul_assoc,← exp_add]
    push_cast
    rw [show -l*t+2*(u*t) = (2*u-l)*t by ring]
  exact exp_regular (by fun_prop) (a := 2*k-l) (b := 2*a-l) (c := C^2 * D a) (d := L^2 * D a)
    (by linarith) (by linarith) (by positivity) (by positivity)
    (fun t _ => est (small t)) (fun t _ => est (large t))

theorem moment_bound {a : ℝ} (ha : 0 < a) (hu : a < 1/2) {M : ℝ} {f : ℝ → ℝ}
    (p : Profile a M f) {s : ℝ} (hs : 1 ≤ s) (ht : s ≤ 1+a)
    (mi : Integrable (fun x => x^s * f x) (volume.restrict (Ioi (0 : ℝ))))
    {q : ℝ} (hq : 0 < q) :
    U a f q ≤ q^(s-a) * ∫ x in Ioi (0:ℝ), x^s*f x := by
  rw [U, ← integral_const_mul]
  refine integral_mono_ae (cut_integrable ha hu p.2.1 hq.le) (mi.const_mul _) ?_
  filter_upwards [p.1, ae_restrict_mem measurableSet_Ioi] with x hf hx
  have xp : 0 < x := hx
  have qp := mul_pos hq xp
  have b : 1-exp (-(q*x)) ≤ (q*x)^(s-a) := by
    rcases le_total (q*x) 1 with h|h
    · have b' : q*x ≤ (q*x)^(s-a) := by
        simpa using rpow_le_rpow_of_exponent_ge qp h (show s-a ≤ 1 by linarith)
      linarith [one_sub_le_exp_neg (q*x)]
    · linarith [one_le_rpow h (by linarith : (0:ℝ) ≤ s-a), exp_pos (-(q*x))]
  rw [Real.mul_rpow hq.le xp.le, ← mul_neg] at b
  have r : x^(s-a) * x^a = x^s := by rw [← rpow_add xp,sub_add_cancel]
  unfold cut weighted
  calc
    _ ≤ (q^(s-a)*x^(s-a)) * (x^a*f x) :=
       mul_le_mul_of_nonneg_right b (mul_nonneg (rpow_nonneg xp.le _) hf)
    _ = _ := by rw [mul_assoc, ← mul_assoc (x^(s-a)), r]

theorem bootstrap {a : ℝ} (ha : 0 < a) (hu : a < 1/2) {M : ℝ} {f : ℝ → ℝ}
    (p : Profile a M f) (n : ℕ) {s : ℝ} (hs : 1 ≤ s) (ht : s ≤ 1+a)
    (hn : s ≤ 1 + n*((1-2*a)/2)) :
    Integrable (fun x => x^s * f x) (volume.restrict (Ioi (0 : ℝ))) := by
  induction n generalizing s with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, add_zero] at hn
    rw [le_antisymm hn hs]
    simpa only [rpow_one, IntegrableOn] using p.2.1
  | succ n ih =>
    let u : ℝ := min (1+a) (1+n*((1-2*a)/2))
    have h1 : 1 ≤ u := le_min (by linarith) (by
      have h : 0 < (1-2*a)/2 := by linarith
      exact le_add_of_nonneg_right (by positivity))
    have h2 : u ≤ 1+a := min_le_left _ _
    have mi := ih h1 h2 (min_le_right _ _)
    have hh : s < 2*(u-a) := by
      push_cast at hn
      unfold u
      rcases le_total (1+a) (1+(n:ℝ)*((1-2*a)/2)) with h|h
      · rw [min_eq_left h]; linarith
      · rw [min_eq_right h]; nlinarith [show 0 ≤ (n:ℝ)*((1-2*a)/2) from
          mul_nonneg (Nat.cast_nonneg _) (by linarith)]
    have it : Integrable (fun t => exp (-s*t)*B f (exp t*1)) := by
      simp only [mul_one]
      apply (weighted_test ha hu p (k := u-a) (C := ∫ x in Ioi (0:ℝ), x^u*f x)
        (l := s) (by linarith) hh ?_).int
      intro t
      have h := moment_bound ha hu p h1 h2 mi (exp_pos t)
      rw [Real.rpow_def_of_pos (exp_pos _),log_exp,mul_comm t] at h
      exact h
    let C := Gamma (2-s) / s
    have cp : 0 < C := div_pos (Gamma_pos_of_pos (by linarith)) (by linarith)
    let g := fun x : ℝ => C*x^s
    have gp (x : ℝ) (hx : 0 < x) : 0 < g x := mul_pos cp (rpow_pos_of_pos hx _)
    have row : ∀ x : ℝ, 0 < x → (∫ v, exp (-s*v) * cutoff (exp v*(1*x))) = g x := by
      intro x hx
      rw [one_mul, cutoff_mellin (by linarith : (0:ℝ) < s) (by linarith) hx]
      unfold g C
      ring
    obtain ⟨gi,_⟩ := profile_swap (g := g) (k := fun v => exp (-s*v)) p one_pos
      (by fun_prop) (fun v => (exp_pos _).le) gp row (Or.inl it)
    have eq : (fun x => x^s*f x) = fun x => C⁻¹*(g x*f x) := by
      funext x
      simp only [g, mul_assoc, inv_mul_cancel_left₀ cp.ne']
    rw [eq]
    exact gi.const_mul _

theorem mellin_int {a : ℝ} (ha : 0 < a) (hu : a < 1/2) {M : ℝ} {f : ℝ → ℝ} (p : Profile a M f) :
    Integrable (fun t => exp (-(1+a)*t)*B f (exp t*1)) := by
  simp only [mul_one]
  have dp : 0 < (1-2*a)/2 := by linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (a/((1-2*a)/2))
  have mi := bootstrap ha hu p n (s := 1+a) (by linarith) le_rfl
    (by linarith [(div_lt_iff₀ dp).mp hn])
  apply (weighted_test ha hu p (k := 1+a-a) (C := ∫ x in Ioi (0:ℝ), x^(1+a)*f x)
    (l := 1+a) (by linarith) (by linarith) ?_).int
  intro t
  have h := moment_bound ha hu p (by linarith) le_rfl mi (exp_pos t)
  rw [Real.rpow_def_of_pos (exp_pos _),log_exp,mul_comm t] at h
  exact h
theorem mellin_data {a : ℝ} (ha : 0 < a) (hu : a < 1/2) {M : ℝ} {f : ℝ → ℝ} (p : Profile a M f) :
    (0 < M → 0 < H a f) ∧ Integrable (fun x => x^(1+a) * f x) (volume.restrict (Ioi (0 : ℝ))) := by
  let C := Gamma (2-(1+a)) / (1+a)
  have cp : 0 < C := div_pos (Gamma_pos_of_pos (by linarith)) (by linarith)
  let g := fun x : ℝ => C*x^(1+a)
  have gp (x : ℝ) (hx : 0 < x) : 0 < g x := mul_pos cp (rpow_pos_of_pos hx _)
  have row : ∀ x : ℝ, 0 < x → (∫ v, exp (-(1+a)*v) * cutoff (exp v*(1*x))) = g x := by
    intro x hx
    rw [one_mul, cutoff_mellin (by linarith : (0:ℝ) < (1+a)) (by linarith) hx]
    unfold g C
    ring
  obtain ⟨gi,ge⟩ := profile_swap (g := g) (k := fun v => exp (-(1+a)*v)) p one_pos
    (by fun_prop) (fun v => (exp_pos _).le) gp row (Or.inl (mellin_int ha hu p))
  refine ⟨?_, ?_⟩
  · intro hm
    rw [H_log, ge]
    have nn : 0 ≤ᵐ[(volume.restrict (Ioi (0 : ℝ)))] (fun x => g x * f x) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi, p.1] with x hx hf using
        mul_nonneg (gp x hx).le hf
    refine lt_of_le_of_ne (integral_nonneg_of_ae nn) ?_
    intro eq
    have zero := (integral_eq_zero_iff_of_nonneg_ae nn gi).mp eq.symm
    have mz : (fun x => x*f x) =ᵐ[(volume.restrict (Ioi (0 : ℝ)))] 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi, zero] with x hx hz
      exact mul_eq_zero_of_right x ((mul_eq_zero.mp hz).resolve_left (gp x hx).ne')
    apply hm.ne'
    rw [← p.2.2.1, integral_congr_ae mz]
    exact integral_zero ℝ ℝ
  · have eq : (fun x => x^(1+a)*f x) = fun x => C⁻¹*(g x*f x) := by
      funext x
      simp only [g, mul_assoc, inv_mul_cancel_left₀ cp.ne']
    rw [eq]
    exact gi.const_mul _

/-! ## Regularity of the logarithmic transform -/

theorem U_linear {α : ℝ} (ha : 0 < α) (hu : α < 1/2) {M q : ℝ} {f : ℝ → ℝ} (p : Profile α M f) (hq : 0 < q) :
    U α f q ≤ q * ∫ x in Ioi 0, x^(1+α)*f x := by
  rw [U, ← integral_const_mul]
  apply integral_mono_ae (cut_integrable ha hu p.2.1 hq.le) ((mellin_data ha hu p).2.const_mul _)
  filter_upwards [ae_restrict_mem measurableSet_Ioi, p.1] with x hx hf
  have xp : 0 < x := hx
  have e : x^(1+α) = x * x^α := by
    rw [rpow_add xp, rpow_one]
  unfold cut weighted
  rw [e]
  have a : 1-exp (q*(-x)) ≤ q*x := by rw [mul_neg]; linarith [one_sub_le_exp_neg (q*x)]
  linarith only [mul_le_mul_of_nonneg_right a (mul_nonneg (rpow_nonneg xp.le α) hf)]

theorem regularity {a : ℝ} (ha : 0 < a) (hu : a < 1/2) {M : ℝ} {f : ℝ → ℝ}
    (p : Profile a M f) : Test (J a f) := by
  let C := ∫ x in Ioi 0, x^(1+a)*f x
  apply weighted_test ha hu p (k := 1) (l := 3/2+a) (C := C) (by linarith) (by linarith)
  intro t
  rw [one_mul]
  exact U_linear ha hu p (exp_pos t)

/-! ## Past convolutions and decomposition of the logarithmic kernel -/

def logKernel (a v : ℝ) :=
  if v ≤ 0 then a * exp (3/2*v)
  else exp (3/2*v) * ((exp (-v) - a) / (1-exp (-v))^a + a)

theorem logKernel_split (a v : ℝ) :
    logKernel a v = a * leftKernel (3/2) v - (1-a^2) * leftKernel (1/2) v +
      residual a v + (1-a^2) * exp (1/2*v) := by
  by_cases h : v ≤ 0
  · simp [logKernel,leftKernel,residual,indicator,h,not_lt.mpr h]
  · have h' := lt_of_not_ge h
    have e : exp (3/2*v) * exp (-v) = exp (1/2*v) := by
      rw [← exp_add]; congr 1; ring
    have hp : 0 < 1-exp (-v) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
    simp only [logKernel,leftKernel,residual,indicator,mem_Iic,h,h',if_true,if_false,
      rpow_neg hp.le,div_eq_mul_inv (exp (-v)-a)]
    linear_combination (1-a^2)*e

theorem log_balance {a : ℝ} (ha : 0 < a) (hu : a < 1/2) {j : ℝ → ℝ} (hj : Test j) (hm : Integrable (fun s => exp (1/2*s) * j s)) (t : ℝ) :
    future (logKernel a) j t = a * past (3/2) j t - (1-a^2) * past (1/2) j t +
      future (residual a) j t + (1-a^2) * exp (-(1/2)*t) * moment (1/2) j := by
  let F := fun s => exp (1/2*s) * j s
  have fi : Integrable F := hm
  have pi := (hj.action (left_int (by norm_num : (0:ℝ) < 3/2)) t).const_mul (a : ℝ)
  have qi := (hj.action (left_int (by norm_num : (0:ℝ) < 1/2)) t).const_mul ((1-a^2) : ℝ)
  have ki := hj.action (proveEstimates a ha hu).integrable t
  let c := (1-a^2) * exp (-(1/2)*t)
  have mi := (fi.comp_add_left t).const_mul c
  have eq : (fun v => logKernel a v * j (t+v)) = fun v =>
      a * (leftKernel (3/2) v * j (t+v)) - (1-a^2) * (leftKernel (1/2) v * j (t+v)) +
      residual a v * j (t+v) + c * F (t+v) := by
    funext v
    have e : exp (1/2*v) = exp (-(1/2)*t) * exp (1/2*(t+v)) := by
      rw [← exp_add]; congr 1; ring
    rw [logKernel_split, e]
    unfold c F
    ring
  unfold past future
  have ip : Integrable (fun v => a * (leftKernel (3/2) v * j (t+v)) -
      (1-a^2) * (leftKernel (1/2) v * j (t+v))) := pi.sub qi
  have it : Integrable (fun v => a * (leftKernel (3/2) v * j (t+v)) -
      (1-a^2) * (leftKernel (1/2) v * j (t+v)) + residual a v * j (t+v)) := ip.add ki
  rw [eq, integral_add it mi, integral_add ip ki, integral_sub pi qi,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_add_left_eq_self F t]
  rfl

/-! ## An antiderivative for the transformed kernel -/

def densityK (α v : ℝ) := logKernel α v * exp (-(3/2+α)*v)
def primitiveK (α v : ℝ) := exp (-α*v) * (1 - (1-exp (-v))^(1-α))

theorem density_meas (α : ℝ) : Measurable (densityK α) := by
  unfold densityK logKernel
  apply Measurable.mul
  · apply Measurable.ite measurableSet_Iic <;> fun_prop (disch := intros; linarith)
  · fun_prop

theorem density_nonneg {α : ℝ} (ha : 0 < α) (hu : α < 1/2) (v : ℝ) : 0 ≤ densityK α v := by
  unfold densityK
  apply mul_nonneg _ (exp_pos _).le
  rcases le_total v 0 with h|h
  · rw [logKernel, if_pos h]
    positivity
  · rcases h.eq_or_lt with z|z
    · rw [← z, logKernel, if_pos le_rfl]; positivity
    have e := logKernel_split α v
    simp only [leftKernel, indicator, mem_Iic, not_le.mpr z, if_false] at e
    rw [e]
    have hn := (proveEstimates α ha hu).nonneg v
    have hp : 0 ≤ 1-α^2 := by nlinarith
    linarith only [hn,mul_nonneg hp (exp_pos (1/2*v)).le]

theorem density_pos_eq (α : ℝ) {v : ℝ} (h : 0 < v) :
    densityK α v = exp (-α*v) * ((exp (-v) - α)/(1-exp (-v))^α + α) := by
  unfold densityK logKernel
  rw [if_neg h.not_ge, mul_right_comm, ← exp_add,
    show (3:ℝ)/2*v + -(3/2+α)*v = -α*v by ring]

theorem primitive_diff (α : ℝ) {v : ℝ} (h : 0 < v) :
    HasDerivAt (primitiveK α) (-densityK α v) v := by
  have f : 0 < 1-exp (-v) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  have a := (hasDerivAt_id' v).neg.exp
  have b' := ((a.const_sub 1).rpow_const (p := (1-α)) (Or.inl f.ne')).const_sub 1
  have e : (1-exp (-v))^(1-α) = (1-exp (-v))/(1-exp (-v))^α := by
    rw [Real.rpow_sub f, Real.rpow_one]
  unfold primitiveK
  convert! (((hasDerivAt_id' v).const_mul (-α:ℝ)).exp.mul b') using 1
  simp only [Pi.neg_apply]
  rw [show (1-α)-1 = -α by ring, rpow_neg f.le, density_pos_eq α h, e]
  have fp := rpow_pos_of_pos f α
  field_simp
  ring

theorem primitive_lim {α : ℝ} (ha : 0 < α) (hu : α < 1/2) : Tendsto (primitiveK α) atTop (𝓝 0) := by
  have h : Tendsto (fun v : ℝ => exp (-α*v)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith : (-α:ℝ) < 0))
  have i : Tendsto (fun v : ℝ => exp (-v)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have c : Continuous (fun x : ℝ => 1 - (1-x)^(1-α)) := by fun_prop (disch := intros; linarith)
  unfold primitiveK
  simpa only [zero_mul, Function.comp_apply] using h.mul (c.continuousAt.tendsto.comp i)

theorem density_tail_pos {α : ℝ} (ha : 0 < α) (hu : α < 1/2) {s : ℝ} (hs : 0 ≤ s) : IntegrableOn (densityK α) (Ioi s) ∧
    (∫ v in Ioi s, densityK α v) = primitiveK α s := by
  have c : Continuous (primitiveK α) := by unfold primitiveK; fun_prop (disch := intros; linarith)
  have d : ∀ v ∈ Ioi s, HasDerivAt (primitiveK α) (-densityK α v) v :=
    fun _ hv => primitive_diff α (hs.trans_lt hv)
  have n : ∀ v ∈ Ioi s, -densityK α v ≤ 0 := fun v _ => neg_nonpos.mpr (density_nonneg ha hu v)
  have i := integrableOn_Ioi_deriv_of_nonpos c.continuousWithinAt d n (primitive_lim ha hu)
  have e := integral_Ioi_of_hasDerivAt_of_nonpos c.continuousWithinAt d n (primitive_lim ha hu)
  rw [integral_neg, zero_sub, neg_inj] at e
  exact ⟨integrable_neg_iff.mp i,e⟩

theorem density_tail_neg {α : ℝ} (ha : 0 < α) (hu : α < 1/2) {s : ℝ} (hs : s ≤ 0) : IntegrableOn (densityK α) (Ioi s) ∧
    (∫ v in Ioi s, densityK α v) = exp (-α*s) := by
  let h := fun v : ℝ => α * exp (-α*v)
  have hi (w : ℝ) : IntegrableOn h (Ioi w) :=
    Integrable.const_mul (integrableOn_exp_mul_Ioi (by linarith : (-α:ℝ)<0) w) _
  have he (w : ℝ) : (∫ v in Ioi w, h v) = exp (-α*w) := by
    unfold h
    rw [integral_const_mul, integral_exp_mul_Ioi (by linarith : (-α:ℝ)<0)]
    field_simp
  have eq : EqOn h (densityK α) (Ioc s 0) := by
    intro v hv
    unfold h densityK logKernel
    rw [if_pos hv.2, mul_assoc, ← exp_add, show (3:ℝ)/2*v + -(3/2+α)*v = -α*v by ring]
  obtain ⟨i,e⟩ := density_tail_pos ha hu (s := 0) le_rfl
  have z : primitiveK α 0 = 1 := by simp [primitiveK, Real.zero_rpow (by linarith : 1-α ≠ 0)]
  have it : IntegrableOn (densityK α) (Ioc s 0) :=
    ((hi s).mono_set Ioc_subset_Ioi_self).congr_fun eq measurableSet_Ioc
  have all : IntegrableOn (densityK α) (Ioi s) := by
    rw [← Ioc_union_Ioi_eq_Ioi hs]
    exact it.union i
  refine ⟨all, ?_⟩
  have d := intervalIntegral.integral_Ioi_sub_Ioi all hs
  rw [intervalIntegral.integral_of_le hs, ← setIntegral_congr_fun measurableSet_Ioc eq,
    ← intervalIntegral.integral_of_le hs, ← intervalIntegral.integral_Ioi_sub_Ioi (hi s) hs,
    he, he, e, z, mul_zero, exp_zero] at d
  linarith

/-! ## The integral equation in logarithmic coordinates -/

def gammaPart (α r : ℝ) := r ^ (1-α) * exp (-r)
def shiftedPart (α z : ℝ) := (Ioi z).indicator (fun r => (r-z) ^ (1-α) * exp (-r))

theorem gammaPart_int {α : ℝ} (hu : α < 1/2) : (∫ r in Ioi 0, gammaPart α r) = Gamma (2-α) := by
  have e := integral_rpow_mul_exp_neg_mul_Ioi (by linarith : (0:ℝ)<2-α) one_pos
  rw [show 2-α-1=1-α by ring] at e
  simpa [gammaPart] using e

theorem shiftedPart_int {α : ℝ} (hu : α < 1/2) {z : ℝ} (hz : 0 < z) :
    (∫ r in Ioi 0, shiftedPart α z r) = exp (-z)*Gamma (2-α) := by
  rw [shiftedPart, setIntegral_indicator measurableSet_Ioi,
    inter_eq_self_of_subset_right (Ioi_subset_Ioi hz.le), integral_shift, ← gammaPart_int hu,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with r
  rw [add_sub_cancel_left, neg_add, exp_add, gammaPart]
  ring

theorem scaled_tail {α : ℝ} (ha : 0 < α) (hu : α < 1/2) {z : ℝ} {r : ℝ} (hz : 0 < z) (hr : 0 < r) :
    IntegrableOn (densityK α) (Ioi (log (r/z))) ∧
    (∫ v in Ioi (log (r/z)), densityK α v) * (r * exp (-r)) =
      z^α * (gammaPart α r - shiftedPart α z r) := by
  have b0 := div_pos hr hz
  have e : exp (-α*log (r/z)) * r = z^α*r^(1-α) := by
    rw [mul_comm (-α:ℝ), ← rpow_def_of_pos b0, rpow_neg b0.le,
      div_rpow hr.le hz.le, rpow_sub hr, rpow_one]
    have rp := rpow_pos_of_pos hr α
    have zp := rpow_pos_of_pos hz α
    field_simp
  rcases le_or_gt r z with lo|hi
  · have l : log (r/z) ≤ 0 := log_nonpos b0.le ((div_le_one hz).mpr lo)
    obtain ⟨i,h⟩ := density_tail_neg ha hu l
    refine ⟨i, ?_⟩
    rw [h, shiftedPart, indicator_of_notMem (show r ∉ Ioi z from not_lt.mpr lo),
      sub_zero, ← mul_assoc, e, gammaPart, mul_assoc]
  · have l : 0 ≤ log (r/z) := log_nonneg ((one_le_div hz).mpr hi.le)
    obtain ⟨i,h⟩ := density_tail_pos ha hu l
    have b1 : exp (-log (r/z)) = z/r := by rw [exp_neg, exp_log b0, inv_div]
    have b2 : r^(1-α)*(1-z/r)^(1-α) = (r-z)^(1-α) := by
      rw [← Real.mul_rpow hr.le (sub_nonneg.mpr ((div_le_one hr).mpr hi.le))]
      rw [mul_sub, mul_one, mul_div_cancel₀ _ hr.ne']
    refine ⟨i, ?_⟩
    rw [h, primitiveK, b1, shiftedPart, indicator_of_mem (show r ∈ Ioi z from hi), gammaPart, ← b2]
    linear_combination (1 - (1-z/r)^(1-α)) * exp (-r) * e

theorem scalar_balance {α : ℝ} (ha : 0 < α) (hu : α < 1/2) {z : ℝ} (hz : 0 < z) :
    (∫ v, densityK α v * cutoff (exp v*z)) =
      Gamma (2-α) * z^α * (1-exp (-z)) := by
  have gp := Gamma_pos_of_pos (by linarith : (0:ℝ)<2-α)
  have gi : Integrable (gammaPart α) (volume.restrict (Ioi (0 : ℝ))) :=
    Integrable.of_integral_ne_zero ((gammaPart_int hu).trans_gt gp).ne'
  have si : Integrable (shiftedPart α z) (volume.restrict (Ioi (0 : ℝ))) :=
    Integrable.of_integral_ne_zero ((shiftedPart_int hu hz).trans_gt (mul_pos (exp_pos _) gp)).ne'
  have h : Integrable (fun r => z^α*(gammaPart α r-shiftedPart α z r)) (volume.restrict (Ioi (0 : ℝ))) :=
    (gi.sub si).const_mul _
  rw [cutoff_swap hz (density_meas α) (density_nonneg ha hu) h (fun _ hr => scaled_tail ha hu hz hr),
    integral_const_mul, integral_sub gi si, gammaPart_int hu, shiftedPart_int hu hz]
  ring

theorem B_balance {α : ℝ} (ha : 0 < α) (hu : α < 1/2) {M z : ℝ} {f : ℝ → ℝ} (p : Profile α M f) (hz : 0 < z) :
    (∫ v, densityK α v * B f (exp v*z)) = Gamma (2-α) * z^α * U α f z := by
  let g := fun x : ℝ => Gamma (2-α) * (z*x)^α * (1-exp (-(z*x)))
  have gp (x : ℝ) (hx : 0 < x) : 0 < g x :=
    mul_pos (mul_pos (Gamma_pos_of_pos (by linarith)) (rpow_pos_of_pos (mul_pos hz hx) _))
      (sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hz hx))))
  let c := Gamma (2-α) * z^α
  have eq : (fun x => g x * f x) =ᵐ[(volume.restrict (Ioi (0 : ℝ)))] fun x => c * cut α f z x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    unfold g c cut weighted
    rw [Real.mul_rpow hz.le (le_of_lt hx), mul_neg]
    ring
  have gi := (Integrable.const_mul (cut_integrable ha hu p.2.1 hz.le) c).congr eq.symm
  have a := profile_swap p hz (density_meas α) (density_nonneg ha hu) gp
    (fun x hx => scalar_balance ha hu (mul_pos hz hx)) (Or.inr gi)
  rw [a.2, integral_congr_ae eq, integral_const_mul]
  rfl

theorem log_equation {α : ℝ} (ha : 0 < α) (hu : α < 1/2) {M : ℝ} {f : ℝ → ℝ} (p : Profile α M f) (t : ℝ) :
    Gamma (2-α) * (exp (-(3/2-α)*t) * logU α f t) = future (logKernel α) (J α f) t := by
  have a : future (logKernel α) (J α f) t =
      exp (-(3/2+α)*t) * ∫ v, densityK α v * B f (exp v * exp t) := by
    unfold future
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with v
    rw [J, mul_add, exp_add, exp_add, mul_comm (exp v) (exp t), densityK]
    ring
  rw [a, B_balance ha hu p (exp_pos _), rpow_def_of_pos (exp_pos _), log_exp, logU]
  have e : exp (-(3/2-α)*t) * exp (-α*t) = exp (-(3/2+α)*t) * exp (t*α) := by
    rw [← exp_add, ← exp_add]; congr 1; ring
  linear_combination Gamma (2-α) * U α f (exp t) * e

/-! ## Cancellation after matching the moments -/

theorem future_diff {j g k : ℝ → ℝ} (hj : Test j) (hg : Test g)
    (hk : Integrable k) (t : ℝ) :
    future k (fun x => j x - g x) t = future k j t - future k g t := by
  unfold future
  simp_rw [mul_sub]
  exact integral_sub (hj.action hk t) (hg.action hk t)

theorem single_balance {a : ℝ} (ha : 0 < a) (hu : a < 1/2) {M : ℝ} {f : ℝ → ℝ}
    (p : Profile a M f) (t : ℝ) :
    Gamma (2-a) * (exp (-(3/2-a)*t)*logU a f t) =
      a * past (3/2) (J a f) t - (1-a^2) * past (1/2) (J a f) t +
      future (residual a) (J a f) t + (1-a^2)*exp (-(1/2)*t)*H a f := by
  have hi : Integrable (fun s => exp (1/2*s) * J a f s) := by
    have e : (fun s => exp (1/2*s) * J a f s) =
        (fun t => exp (-(1+a)*t)*B f (exp t*1)) := by
      funext t
      rw [J, mul_one,← mul_assoc,← exp_add]
      congr 2
      ring
    rw [e]
    exact mellin_int ha hu p
  rw [log_equation ha hu p,log_balance ha hu (regularity ha hu p) hi,moment_J]

theorem log_quadratic {a : ℝ} (ha : 0 < a) (hu : a < 1/2) {M : ℝ} {f : ℝ → ℝ}
    (p : Profile a M f) (t : ℝ) :
    J a f t = exp (-(3/2-a)*t) * logU a f t ^ 2 * D a := by
  rw [J,quadratic ha hu p (exp_pos _).le,logU,mul_pow,← exp_nat_mul,
    ← mul_assoc (exp (-(3/2-a)*t)),← exp_add]
  push_cast
  rw [show -(3/2-a)*t+2*(-a*t)=-(3/2+a)*t by ring]
  ring

theorem matched_system {a : ℝ} (ha : 0 < a) (hu : a < 1/2) {M N : ℝ} {f g : ℝ → ℝ}
    (p : Profile a M f) (q : Profile a N g) (hm : H a f = H a g) :
    System a (fun t => J a f t - J a g t) := by
  have x := regularity ha hu p
  have y := regularity ha hu q
  let j := fun t => J a f t - J a g t
  have z : Test j := x.sub y
  have rp : (0:ℝ) < 3/2 := by norm_num
  have rq : (0:ℝ) < 1/2 := by norm_num
  refine ⟨z, past (3/2) j, past (1/2) j,
    (fun t => exp (-(3/2-a)*t) * (logU a f t - logU a g t)),
    (fun t => logU a f t * D a + logU a g t * D a),
    past_test rp z,past_test rq z,past_deriv rp z,past_deriv rq z,rfl,rfl,?_,?_,?_⟩
  · intro t
    unfold j past
    rw [future_diff x y (left_int rp),future_diff x y (left_int rq),
      future_diff x y (proveEstimates a ha hu).integrable]
    have i := single_balance ha hu p t
    have k := single_balance ha hu q t
    rw [hm] at i
    unfold past at i k
    linarith only [i,k]
  · intro t
    dsimp only
    rw [log_quadratic ha hu p,log_quadratic ha hu q]
    ring
  · intro t
    have r := logU_bound ha hu p t
    have s := logU_bound ha hu q t
    exact ⟨add_nonneg r.1 s.1,(add_le_add r.2 s.2).trans_eq (by unfold cap; ring)⟩

/-! ## Change of variables in the flux integral -/


theorem ae_scale {r : ℝ} (hr : 0 < r) {P : ℝ → Prop}
    (h : ∀ᵐ x ∂volume.restrict (Ioi (0:ℝ)), P x) :
    ∀ᵐ x ∂volume.restrict (Ioi (0:ℝ)), P (r*x) := by
  rw [ae_restrict_iff' measurableSet_Ioi] at h ⊢
  have k : ∀ᵐ y ∂Measure.map (fun x : ℝ => r*x) volume, y ∈ Ioi (0:ℝ) → P y := by
    rw [Real.map_volume_mul_left hr.ne']
    exact Measure.ae_smul_measure h _
  filter_upwards [ae_of_ae_map (measurable_const_mul r).aemeasurable k] with x hx px
  exact hx (mul_pos hr px)

theorem scale_interval {r : ℝ} (hr : 0 < r) (x : ℝ) (F : ℝ → ℝ)
    (h : IntegrableOn F (Ioo 0 (r*x))) :
    IntegrableOn (fun y => F (r*y)) (Ioo 0 x) ∧
    (∫ y in Ioo 0 x, F (r*y)) = r⁻¹ * ∫ y in Ioo 0 (r*x), F y := by
  let G := (Ioo 0 (r*x)).indicator F
  have eq : (Ioo 0 x).indicator (fun y => F (r*y)) = fun y => G (r*y) := by
    funext y
    unfold G
    rw [← indicator_comp_right (fun v => r*v),preimage_const_mul_Ioo₀ _ _ hr,zero_div,
      mul_div_cancel_left₀ _ hr.ne']
    rfl
  constructor
  · rw [← integrable_indicator_iff measurableSet_Ioo,eq]
    exact (integrable_comp_mul_left_iff G hr.ne').mpr (h.integrable_indicator measurableSet_Ioo)
  · rw [← integral_indicator measurableSet_Ioo,eq,Measure.integral_comp_mul_left,
      abs_of_pos (inv_pos.mpr hr),smul_eq_mul]
    unfold G
    rw [integral_indicator measurableSet_Ioo]

theorem pow2_scale {r : ℝ} (hr : 0 < r) (a : ℝ) :
    r^(2*a) = (r^a)^2 := by
  rw [two_mul,rpow_add hr,sq]

theorem dilate_apply {r : ℝ} (hr : 0 < r) (a : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    dilate a r f x = r*(r^a)^2 * f (r*x) := by
  rw [dilate,rpow_add hr,rpow_one,pow2_scale hr]

theorem dilate_weight {r : ℝ} (hr : 0 < r) (a : ℝ) (f : ℝ → ℝ) {x : ℝ} (hx : 0 < x) :
    weighted a (dilate a r f) x = (r*r^a)*weighted a f (r*x) := by
  unfold weighted
  rw [dilate_apply hr, Real.mul_rpow hr.le hx.le]
  ring

theorem dilate_crossing {r : ℝ} (hr : 0 < r) (a : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    EqOn (crossing a (dilate a r f) x)
      (fun y => (r^a)^2 * crossing a f (r*x) (r*y)) (Ioo 0 x) := by
  intro y hy
  have e : (∫ z in Ioi (x-y), weighted a (dilate a r f) z) =
      r^a * ∫ z in Ioi (r*x-r*y), weighted a f z := by
    have w : EqOn (weighted a (dilate a r f))
        (fun z => (r*r^a)*weighted a f (r*z)) (Ioi (x-y)) :=
      fun z hz => dilate_weight hr a f ((sub_pos.mpr hy.2).trans hz)
    rw [setIntegral_congr_fun measurableSet_Ioi w,integral_const_mul,
      integral_comp_mul_left_Ioi (weighted a f) _ hr,smul_eq_mul,mul_sub]
    field_simp
  unfold crossing
  rw [dilate_weight hr a f hy.1,e]
  ring

/-! ## Dilation of the density and its moment -/

theorem profile_dilate {a : ℝ} {r M : ℝ} {f : ℝ → ℝ} (p : Profile a M f) (hr : 0 < r) :
    Profile a (r^(2*a-1)*M) (dilate a r f) := by
  let G := fun x => x * f x
  have e : (fun x => x*dilate a r f x) = fun x => (r^a)^2 * G (r*x) := by
    funext x
    rw [dilate_apply hr]
    unfold G
    ring
  refine ⟨?_,?_,?_,?_,?_⟩
  · filter_upwards [ae_scale hr p.1] with x hx
    exact mul_nonneg (rpow_pos_of_pos hr _).le hx
  · have h : IntegrableOn (fun x => G (r*x)) (Ioi 0) := by
      rw [integrableOn_Ioi_comp_mul_left_iff G _ hr,mul_zero]
      exact p.2.1
    rw [e]
    exact Integrable.const_mul h _
  · change (∫ x in Ioi 0, (fun t => t*dilate a r f t) x) = _
    rw [e,integral_const_mul,integral_comp_mul_left_Ioi G _ hr,mul_zero,smul_eq_mul,
      rpow_sub_one hr.ne',pow2_scale hr]
    have hg : (∫ x in Ioi 0, G x) = M := p.2.2.1
    rw [hg]
    ring
  · intro s hs
    have h := (integrableOn_Ioi_comp_mul_left_iff (weighted a f) s hr).mpr
      (p.2.2.2.1 _ (mul_pos hr hs))
    exact IntegrableOn.congr_fun (Integrable.const_mul h (r*r^a))
      (fun x hx => (dilate_weight hr a f (hs.trans hx)).symm) measurableSet_Ioi
  · filter_upwards [ae_scale hr p.2.2.2.2] with x hx
    obtain ⟨i,h⟩ := scale_interval hr x (crossing a f (r*x)) hx.1
    have eq := dilate_crossing hr a f x
    refine ⟨IntegrableOn.congr_fun (Integrable.const_mul i ((r^a)^2)) eq.symm measurableSet_Ioo, ?_⟩
    rw [setIntegral_congr_fun measurableSet_Ioo eq,integral_const_mul,h,← hx.2,dilate_apply hr]
    field_simp

theorem dilate_B {r : ℝ} (hr : 0 < r) (a : ℝ) (f : ℝ → ℝ) (s : ℝ) :
    B (dilate a r f) (r*s) = (r^a)^2 * B f s := by
  let g := fun x => cutoff (s*x)*f x
  have e : (fun x => cutoff (r*s*x) * dilate a r f x) =
      fun x => (r*(r^a)^2)*g (r*x) := by
    funext x
    rw [dilate_apply hr, show r*s*x = s*(r*x) by ring]
    unfold g
    ring
  change (∫ x in Ioi 0, (fun t => cutoff (r*s*t) * dilate a r f t) x) =
    (r^a)^2 * ∫ x in Ioi 0, g x
  rw [e,integral_const_mul,integral_comp_mul_left_Ioi g _ hr,mul_zero,smul_eq_mul]
  field_simp

theorem dilate_H {r : ℝ} (hr : 0 < r) (a : ℝ) (f : ℝ → ℝ) :
    H a (dilate a r f) = r^(a-1)*H a f := by
  have e := integral_comp_mul_left_Ioi' (fun s => B (dilate a r f) s * s^(-2-a)) 0 hr
  rw [mul_zero,smul_eq_mul] at e
  unfold H
  rw [← e,← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have sp : 0 < s := hs
  rw [dilate_B hr,Real.mul_rpow hr.le sp.le,rpow_sub_one hr.ne',rpow_sub hr,
    rpow_neg hr.le,rpow_two]
  have rp := rpow_pos_of_pos hr a
  field_simp

/-! ## Uniqueness across the entire interval of exponents -/

theorem proveTransformLaws (a : ℝ) (ha : 0 < a) (hu : a < 1/2) : TransformLaws a := by
  refine ⟨?_, ?_, ?_⟩
  · intro M f hm p
    exact (mellin_data ha hu p).1 hm
  · intro M f r p hr
    exact ⟨profile_dilate p hr,dilate_H hr a f⟩
  · intro M N f g p q h
    exact matched_system ha hu p q h

/-- Uniqueness at each positive mass for every product kernel in the stated range. -/
theorem uniqueness : Goal :=
  reduction proveTransformLaws

end
end ProductKernels

namespace Bio.smoluchowski_self_similar_uniqueness

/-- The profile under the product-kernel comparison is definitionally
equal to the one in the statement module. -/
theorem proof : type_of% @Bio.smoluchowski_self_similar_uniqueness.statement :=
  ProductKernels.uniqueness

end Bio.smoluchowski_self_similar_uniqueness
