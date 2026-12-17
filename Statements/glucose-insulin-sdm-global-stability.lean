import Mathlib

/-!
Formal statement of the biology problem
glucose-insulin-sdm-global-stability: Global stability of the
glucose-insulin single-delay model (SDM) at the fitted parameters
of subjects 7 and 27.
https://lefttosolve.com/biology/p/glucose-insulin-sdm-global-stability

The model (Palumbo, Panunzi and De Gaetano 2007; Li, Wang, De Gaetano,
Palumbo and Panunzi 2012, model (1) there) is, for positive parameters
and delay `tau`,

  `G'(t) = b - e * G(t) - a * G(t) * I(t)`
  `I'(t) = d * f(G(t - tau)) - c * I(t)`,   `f(x) = x^gamma / (alpha^gamma + x^gamma)`

with a unique positive equilibrium `(Gb, Ib)`, characterised by
`b = Gb * (e + a * Ib)` and `d * f(Gb) = c * Ib` (equation (2) of
Li et al. 2012).  The delay-independent sufficient condition
`gamma * a * Ib / (1 + (Gb/alpha)^gamma) <= e + a * Ib` fails for
the fitted parameters below (ratios about 2.09 for subject 7 and
2.76 for subject 27, so the Hopf delay is far beyond the fitted
delay), and the delay-dependent conditions of Li et al. 2012
(Theorem 3 and Corollaries 1 and 2 there) also fail for subjects
7 and 27, although their simulations converge.  The question is
whether `(Gb, Ib)` is globally asymptotically stable (GAS) for
positive continuous initial histories at these fitted parameters
and fitted delays.  The stretch goal in the problem text (GAS for
all delays below the Hopf delay, or a stable periodic orbit) is
not part of this statement: the statement is exactly the question
at the two fitted delays, as posed.

Fitted parameters (Li et al. 2012, captions of Figures 3 and 5),
written as exact fractions:
subject 7:  a = 0.000369212, b = 1.24217, c = 0.18146, d = 18.9992,
            e = 1.0081e-6, alpha = 102.628, gamma = 3.31137,
            tau = 10.1688;
subject 27: a = 6.37576e-5, b = 0.246901, c = 0.09, d = 32.3333,
            e = 5e-5, alpha = 160, gamma = 3.2, tau = 21.25.

Packaging decisions, for reviewer scrutiny:

* A solution is one pair of functions `G I : ℝ → ℝ`, read as the
  history on `[-tau, 0]` and the forward solution on `[0, ∞)`,
  continuous on `[-tau, ∞)`, strictly positive on the history
  interval `[-tau, 0]`, and differentiable at every `t > 0` with
  the two model equations there.  No equation is imposed at
  `t = 0`: for a general continuous history the right derivative
  at `0` need not agree with the history's derivative, and
  requiring differentiability at `0` would exclude genuine
  solutions.  Values at times `< -tau` are unconstrained and
  irrelevant, since the delayed term only reads `G` on
  `[-tau, ∞)`.  Positivity for `t > 0` is not assumed; deriving
  it (the barrier at `0` in each equation) is part of any proof.
  Existence and uniqueness of solutions from a positive history
  (method of steps, with the a priori bounds of the 2007 and
  2012 papers) are standard and are not asserted in the
  statement; the statement quantifies over all global solutions
  in the sense above, and every genuine solution from a positive
  continuous history is one of them.
* `hill alpha gamma x` is the secretion function `f(x)` for
  `x ≥ 0`, written with the real power (the fitted `gamma` are
  not integers) and with `max x 0` in place of `x`, so that the
  formula also defines a value for `x < 0` (there it gives `0`).
  Glucose concentrations of genuine solutions are nonnegative,
  so this extension is never used by a genuine solution; it only
  fixes the meaning of the equation for hypothetical negative
  values, which a proof must rule out from the positive history.
* GAS at an equilibrium `(Gb, Ib)` means Lyapunov stability plus
  global attractivity, in the standard sense for delay equations
  with histories in `C([-tau, 0], ℝ²)`: stability is the
  epsilon-delta condition with closeness measured on the whole
  history interval (pointwise `< delta` there, which for
  continuous histories is the sup-norm condition), and
  attractivity is convergence to `(Gb, Ib)` as `t → ∞` from
  every positive continuous history.
* Uniqueness of the positive equilibrium is stated separately
  from stability: for each fitted parameter set there is exactly
  one pair `(Gb, Ib)` with both components positive satisfying
  the equilibrium equations, and every such pair is GAS (so, by
  uniqueness, the equilibrium of the problem text is).
-/

namespace Bio.glucose_insulin_sdm_global_stability

/-- The insulin secretion function `x^gamma / (alpha^gamma + x^gamma)`
for `x ≥ 0`, extended to all real `x` by `max x 0` (see the header). -/
noncomputable def hill (alpha gamma x : ℝ) : ℝ :=
  (max x 0) ^ gamma / (alpha ^ gamma + (max x 0) ^ gamma)

/-- A global solution of the single-delay model with parameters
`a b c d e alpha gamma tau`: continuous on `[-tau, ∞)`, positive on
the history interval `[-tau, 0]`, and satisfying the two model
equations at every `t > 0`. -/
def IsSolution (a b c d e alpha gamma tau : ℝ) (G I : ℝ → ℝ) : Prop :=
  ContinuousOn G (Set.Ici (-tau)) ∧ ContinuousOn I (Set.Ici (-tau)) ∧
    (∀ s ∈ Set.Icc (-tau) 0, 0 < G s ∧ 0 < I s) ∧
    (∀ t : ℝ, 0 < t → HasDerivAt G (b - e * G t - a * G t * I t) t) ∧
    (∀ t : ℝ, 0 < t →
      HasDerivAt I (d * hill alpha gamma (G (t - tau)) - c * I t) t)

/-- A positive equilibrium of the model: both components positive
and the right-hand sides of the two equations vanish there. -/
def IsPositiveEquilibrium (a b c d e alpha gamma : ℝ) (GbIb : ℝ × ℝ) : Prop :=
  0 < GbIb.1 ∧ 0 < GbIb.2 ∧
    b - e * GbIb.1 - a * GbIb.1 * GbIb.2 = 0 ∧
    d * hill alpha gamma GbIb.1 - c * GbIb.2 = 0

/-- Global asymptotic stability of the equilibrium `GbIb` for the
model with parameters `a b c d e alpha gamma tau`: Lyapunov
stability for histories close to the equilibrium history, and
convergence to the equilibrium from every solution (that is,
from every positive continuous history). -/
def IsGAS (a b c d e alpha gamma tau : ℝ) (GbIb : ℝ × ℝ) : Prop :=
  (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ G I : ℝ → ℝ, IsSolution a b c d e alpha gamma tau G I →
      (∀ s ∈ Set.Icc (-tau) 0, |G s - GbIb.1| < δ ∧ |I s - GbIb.2| < δ) →
      ∀ t : ℝ, 0 ≤ t → |G t - GbIb.1| < ε ∧ |I t - GbIb.2| < ε) ∧
  (∀ G I : ℝ → ℝ, IsSolution a b c d e alpha gamma tau G I →
    Filter.Tendsto G Filter.atTop (nhds GbIb.1) ∧
      Filter.Tendsto I Filter.atTop (nhds GbIb.2))

/-- The full claim for one fitted parameter set: there is a unique
positive equilibrium, and it is globally asymptotically stable at
the fitted delay. -/
def GASAtFittedParameters (a b c d e alpha gamma tau : ℝ) : Prop :=
  (∃! GbIb : ℝ × ℝ, IsPositiveEquilibrium a b c d e alpha gamma GbIb) ∧
  (∀ GbIb : ℝ × ℝ, IsPositiveEquilibrium a b c d e alpha gamma GbIb →
    IsGAS a b c d e alpha gamma tau GbIb)

theorem statement :
    GASAtFittedParameters
      (369212 / 1000000000 : ℝ) (124217 / 100000 : ℝ) (18146 / 100000 : ℝ)
      (189992 / 10000 : ℝ) (10081 / 10000000000 : ℝ) (102628 / 1000 : ℝ)
      (331137 / 100000 : ℝ) (101688 / 10000 : ℝ) ∧
    GASAtFittedParameters
      (637576 / 10000000000 : ℝ) (246901 / 1000000 : ℝ) (9 / 100 : ℝ)
      (323333 / 10000 : ℝ) (1 / 20000 : ℝ) (160 : ℝ)
      (16 / 5 : ℝ) (85 / 4 : ℝ) := by
  sorry

end Bio.glucose_insulin_sdm_global_stability
