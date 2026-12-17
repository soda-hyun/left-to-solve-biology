import Mathlib
import Statements.«glucose-insulin-sdm-global-stability»

/-!
Uniform stability and global attraction for the time-varying observation window.

Adapted from @brightburrow's fixed-delay proof in biology PR #120
(4f5cf1e5778e57839ac279437f9d32e17a5fc0fd), using @dreadloop's statement
from PR #40. See also the variable-delay questions in desk notes #9690 and #11328.
The equilibrium estimates, rational certificates, and much of the Lyapunov
analysis below are due to the original proof. The extension uses a uniform
finite-time barrier and a subinterval estimate for arbitrary observation times.
The conclusion concerns all global classical solutions. Existence is separate.
-/

namespace Bio.glucose_insulin_sdm_global_stability

/-- At each positive time the insulin equation may sample glucose at any
point in the closed lookback window. No regularity of a selector is needed. -/
def WindowSolution (a b c d e alpha gamma tau : ℝ) (G I : ℝ → ℝ) : Prop :=
  ContinuousOn G (Set.Ici (-tau)) ∧ ContinuousOn I (Set.Ici (-tau)) ∧
    (∀ s ∈ Set.Icc (-tau) 0, 0 < G s ∧ 0 < I s) ∧
    (∀ t : ℝ, 0 < t → HasDerivAt G (b - e * G t - a * G t * I t) t) ∧
    (∀ t : ℝ, 0 < t →
      ∃ r ∈ Set.Icc (t - tau) t, HasDerivAt I (d * hill alpha gamma (G r) - c * I t) t)

def WindowStable (a b c d e alpha gamma tau : ℝ) (GbIb : ℝ × ℝ) : Prop :=
  (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ G I : ℝ → ℝ, WindowSolution a b c d e alpha gamma tau G I →
      (∀ s ∈ Set.Icc (-tau) 0, |G s - GbIb.1| < δ ∧ |I s - GbIb.2| < δ) →
      ∀ t : ℝ, 0 ≤ t → |G t - GbIb.1| < ε ∧ |I t - GbIb.2| < ε) ∧
  (∀ G I : ℝ → ℝ, WindowSolution a b c d e alpha gamma tau G I →
    Filter.Tendsto G Filter.atTop (nhds GbIb.1) ∧
      Filter.Tendsto I Filter.atTop (nhds GbIb.2))

def WindowGAS (a b c d e alpha gamma tau : ℝ) : Prop :=
  (∃! GbIb : ℝ × ℝ, IsPositiveEquilibrium a b c d e alpha gamma GbIb) ∧
  (∀ GbIb : ℝ × ℝ, IsPositiveEquilibrium a b c d e alpha gamma GbIb →
    WindowStable a b c d e alpha gamma tau GbIb)

noncomputable def obs {a b c d e α γ τ : ℝ} {G I : ℝ → ℝ}
    (h : WindowSolution a b c d e α γ τ G I) (s : ℝ) : ℝ :=
  if hs : 0 < s then (h.2.2.2.2 s hs).choose else s

lemma obs_spec {a b c d e α γ τ : ℝ} {G I : ℝ → ℝ}
    (h : WindowSolution a b c d e α γ τ G I) {s : ℝ} (hs : 0 < s) :
    obs h s ∈ Set.Icc (s - τ) s ∧
      HasDerivAt I (d * hill α γ (G (obs h s)) - c * I s) s := by
  unfold obs
  rw [dif_pos hs]
  exact (h.2.2.2.2 s hs).choose_spec

/-! ### Section 1: Elementary `hill`, `rpow`, and `log` bounds -/

lemma hill_of_pos {α γ x : ℝ} (hx : 0 < x) :
    hill α γ x = x ^ γ / (α ^ γ + x ^ γ) := by
  simp [hill, max_eq_left (le_of_lt hx)]

lemma hill_nonneg {α γ x : ℝ} (hα : 0 < α) (_hγ : 0 < γ) : 0 ≤ hill α γ x := by
  unfold hill
  have h1 : 0 ≤ (max x 0) ^ γ := Real.rpow_nonneg (le_max_right x 0) γ
  have h2 : 0 < α ^ γ := Real.rpow_pos_of_pos hα γ
  exact div_nonneg h1 (by linarith)

lemma hill_pos {α γ x : ℝ} (hα : 0 < α) (hx : 0 < x) : 0 < hill α γ x := by
  rw [hill_of_pos hx]
  exact div_pos (Real.rpow_pos_of_pos hx γ)
    (add_pos (Real.rpow_pos_of_pos hα γ) (Real.rpow_pos_of_pos hx γ))

lemma hill_lt_one {α γ x : ℝ} (hα : 0 < α) (_hγ : 0 < γ) : hill α γ x < 1 := by
  unfold hill
  have h1 : 0 ≤ (max x 0) ^ γ := Real.rpow_nonneg (le_max_right x 0) γ
  have h2 : 0 < α ^ γ := Real.rpow_pos_of_pos hα γ
  rw [div_lt_one (by linarith)]
  linarith

lemma hill_eq_ratio {α γ x : ℝ} (hα : 0 < α) (hx : 0 < x) :
    hill α γ x = (x / α) ^ γ / (1 + (x / α) ^ γ) := by
  rw [hill_of_pos hx, Real.div_rpow (le_of_lt hx) (le_of_lt hα)]
  have hαg : α ^ γ ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hα γ)
  field_simp [hαg]

lemma hill_strictMonoOn {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ) :
    StrictMonoOn (hill α γ) (Set.Ici 0) := by
  intro x hx y hy hxy
  have hx0 : 0 ≤ x := hx
  have hy0 : 0 ≤ y := hy
  simp only [hill, max_eq_left hx0, max_eq_left hy0]
  have hαp : 0 < α ^ γ := Real.rpow_pos_of_pos hα γ
  have hxp : 0 ≤ x ^ γ := Real.rpow_nonneg hx0 γ
  have hyp : 0 ≤ y ^ γ := Real.rpow_nonneg hy0 γ
  have hlt : x ^ γ < y ^ γ := Real.rpow_lt_rpow hx0 hxy hγ
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

lemma hill_mono {α γ x y : ℝ} (hα : 0 < α) (hγ : 0 < γ) (hx : 0 ≤ x) (hxy : x ≤ y) :
    hill α γ x ≤ hill α γ y :=
  (hill_strictMonoOn hα hγ).monotoneOn hx (le_trans hx hxy) hxy

lemma hill_continuousOn {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ) :
    Continuous (hill α γ) := by
  unfold hill
  have hcont : Continuous (fun x : ℝ => (max x 0) ^ γ) :=
    (continuous_id.max continuous_const).rpow_const (fun _ => Or.inr (le_of_lt hγ))
  apply Continuous.div hcont (continuous_const.add hcont)
  intro x
  have h1 : 0 ≤ (max x 0) ^ γ := Real.rpow_nonneg (le_max_right x 0) γ
  have h2 : 0 < α ^ γ := Real.rpow_pos_of_pos hα γ
  show α ^ γ + (max x 0) ^ γ ≠ 0
  linarith

lemma rpow_le_of_pow_le {r U : ℝ} {m n : ℕ} (hr : 0 < r) (hU : 0 < U) (hn : 0 < n)
    (hpow : r ^ m ≤ U ^ n) :
    r ^ ((m : ℝ) / (n : ℝ)) ≤ U := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1 : (r ^ ((m : ℝ) / (n : ℝ))) ^ (n : ℝ) ≤ U ^ (n : ℝ) := by
    rw [← Real.rpow_mul (le_of_lt hr), div_mul_cancel₀ _ (ne_of_gt hn_pos),
      Real.rpow_natCast, Real.rpow_natCast]
    exact hpow
  have h2 := Real.rpow_le_rpow
    (le_of_lt (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hr _) _)) h1 (le_of_lt (inv_pos.mpr hn_pos))
  rw [← Real.rpow_mul (le_of_lt (Real.rpow_pos_of_pos hr _)), mul_inv_cancel₀ (ne_of_gt hn_pos),
    Real.rpow_one] at h2
  rw [← Real.rpow_mul (le_of_lt hU), mul_inv_cancel₀ (ne_of_gt hn_pos), Real.rpow_one] at h2
  exact h2

lemma le_rpow_of_le_pow {r L : ℝ} {m n : ℕ} (hr : 0 < r) (hL : 0 < L) (hn : 0 < n)
    (hpow : L ^ n ≤ r ^ m) :
    L ≤ r ^ ((m : ℝ) / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1 : L ^ (n : ℝ) ≤ (r ^ ((m : ℝ) / (n : ℝ))) ^ (n : ℝ) := by
    rw [← Real.rpow_mul (le_of_lt hr), div_mul_cancel₀ _ (ne_of_gt hn_pos),
      Real.rpow_natCast, Real.rpow_natCast]
    exact hpow
  have h2 := Real.rpow_le_rpow (le_of_lt (Real.rpow_pos_of_pos hL _)) h1 (le_of_lt (inv_pos.mpr hn_pos))
  rw [← Real.rpow_mul (le_of_lt hL), mul_inv_cancel₀ (ne_of_gt hn_pos), Real.rpow_one] at h2
  rw [← Real.rpow_mul (le_of_lt (Real.rpow_pos_of_pos hr _)), mul_inv_cancel₀ (ne_of_gt hn_pos),
    Real.rpow_one] at h2
  exact h2

lemma frac_mono_of_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    x / (1 + x) ≤ y / (1 + y) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

lemma log_ratio_hasDerivAt {z : ℝ} (hz0 : -1 < z) (hz1 : z < 1) :
    HasDerivAt (fun t : ℝ => Real.log ((1 + t) / (1 - t))) (2 / (1 - z ^ 2)) z := by
  have h1 : 0 < 1 + z := by linarith
  have h2 : 0 < 1 - z := by linarith
  have hnum : HasDerivAt (fun t : ℝ => 1 + t) 1 z :=
    ((hasDerivAt_const z (1 : ℝ)).fun_add (hasDerivAt_id z)).congr_deriv (by ring)
  have hden : HasDerivAt (fun t : ℝ => 1 - t) (-1) z :=
    ((hasDerivAt_const z (1 : ℝ)).fun_sub (hasDerivAt_id z)).congr_deriv (by ring)
  have hdiv : HasDerivAt (fun t : ℝ => (1 + t) / (1 - t))
      ((1 * (1 - z) - (1 + z) * (-1)) / (1 - z) ^ 2) z :=
    hnum.div hden (ne_of_gt h2)
  have hpos : (1 + z) / (1 - z) ≠ 0 := ne_of_gt (div_pos h1 h2)
  exact (hdiv.log hpos).congr_deriv (by
    have h1n : 1 + z ≠ 0 := ne_of_gt h1
    have h2n : 1 - z ≠ 0 := ne_of_gt h2
    have hsq : 1 - z ^ 2 ≠ 0 := by nlinarith
    field_simp [h1n, h2n, hsq]; ring)

lemma log_ratio_ge {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    2 * (z + z ^ 3 / 3 + z ^ 5 / 5) ≤ Real.log ((1 + z) / (1 - z)) := by
  let g : ℝ → ℝ := fun t => Real.log ((1 + t) / (1 - t)) - 2 * (t + t ^ 3 / 3 + t ^ 5 / 5)
  have hmono : MonotoneOn g (Set.Icc 0 z) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 z)
    · intro t ht
      have ht1 : t < 1 := lt_of_le_of_lt ht.2 hz1
      have hd_log := log_ratio_hasDerivAt (by linarith [ht.1]) ht1
      have hd_poly : HasDerivAt (fun s : ℝ => 2 * (s + s ^ 3 / 3 + s ^ 5 / 5))
          (2 * (1 + t ^ 2 + t ^ 4)) t := by
        have h3 : HasDerivAt (fun s : ℝ => s ^ 3 / 3) (t ^ 2) t :=
          ((hasDerivAt_pow 3 t).div_const 3).congr_deriv (by ring)
        have h5 : HasDerivAt (fun s : ℝ => s ^ 5 / 5) (t ^ 4) t :=
          ((hasDerivAt_pow 5 t).div_const 5).congr_deriv (by ring)
        exact (((hasDerivAt_id t).fun_add h3).fun_add h5).const_mul 2
      exact (hd_log.fun_sub hd_poly).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have ht1 : t < 1 := lt_trans ht.2 hz1
      have hd_log := log_ratio_hasDerivAt (by linarith [ht.1]) ht1
      have hd_poly : HasDerivAt (fun s : ℝ => 2 * (s + s ^ 3 / 3 + s ^ 5 / 5))
          (2 * (1 + t ^ 2 + t ^ 4)) t := by
        have h3 : HasDerivAt (fun s : ℝ => s ^ 3 / 3) (t ^ 2) t :=
          ((hasDerivAt_pow 3 t).div_const 3).congr_deriv (by ring)
        have h5 : HasDerivAt (fun s : ℝ => s ^ 5 / 5) (t ^ 4) t :=
          ((hasDerivAt_pow 5 t).div_const 5).congr_deriv (by ring)
        exact (((hasDerivAt_id t).fun_add h3).fun_add h5).const_mul 2
      exact (hd_log.fun_sub hd_poly).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have ht1 : t < 1 := lt_trans ht.2 hz1
      have hd_log := log_ratio_hasDerivAt (by linarith [ht.1]) ht1
      have hd_poly : HasDerivAt (fun s : ℝ => 2 * (s + s ^ 3 / 3 + s ^ 5 / 5))
          (2 * (1 + t ^ 2 + t ^ 4)) t := by
        have h3 : HasDerivAt (fun s : ℝ => s ^ 3 / 3) (t ^ 2) t :=
          ((hasDerivAt_pow 3 t).div_const 3).congr_deriv (by ring)
        have h5 : HasDerivAt (fun s : ℝ => s ^ 5 / 5) (t ^ 4) t :=
          ((hasDerivAt_pow 5 t).div_const 5).congr_deriv (by ring)
        exact (((hasDerivAt_id t).fun_add h3).fun_add h5).const_mul 2
      rw [(hd_log.fun_sub hd_poly).deriv]
      have hden : 0 < 1 - t ^ 2 := by nlinarith [ht.1]
      rw [sub_nonneg, le_div_iff₀ hden]
      nlinarith [sq_nonneg (t ^ 3)]
  have h0z := hmono ⟨le_rfl, hz0⟩ ⟨hz0, le_rfl⟩ hz0
  simp only [g, add_zero, sub_zero, div_one, Real.log_one, zero_pow (by norm_num : 3 ≠ 0),
    zero_pow (by norm_num : 5 ≠ 0), zero_div, mul_zero] at h0z
  linarith

lemma log_ratio_le {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    Real.log ((1 + z) / (1 - z)) ≤ 2 * (z + z ^ 3 / 3 + z ^ 5 / (5 * (1 - z ^ 2))) := by
  let g : ℝ → ℝ := fun t =>
    2 * (t + t ^ 3 / 3 + t ^ 5 / (5 * (1 - t ^ 2))) - Real.log ((1 + t) / (1 - t))
  have hderiv : ∀ t : ℝ, 0 ≤ t → t < 1 →
      HasDerivAt g (2 * (2 * t ^ 6 / (5 * (1 - t ^ 2) ^ 2))) t := by
    intro t ht0 ht1
    have hden_pos : 0 < 1 - t ^ 2 := by nlinarith
    have hden_ne : 5 * (1 - t ^ 2) ≠ 0 := by positivity
    have h3 : HasDerivAt (fun s : ℝ => s ^ 3 / 3) (t ^ 2) t :=
      ((hasDerivAt_pow 3 t).div_const 3).congr_deriv (by ring)
    have h5num : HasDerivAt (fun s : ℝ => s ^ 5) (5 * t ^ 4) t :=
      (hasDerivAt_pow 5 t).congr_deriv (by ring)
    have h5den : HasDerivAt (fun s : ℝ => 5 * (1 - s ^ 2)) (-10 * t) t := by
      have hsq : HasDerivAt (fun s : ℝ => 1 - s ^ 2) (-2 * t) t :=
        ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_pow 2 t)).congr_deriv (by ring)
      exact (hsq.const_mul 5).congr_deriv (by ring)
    have h5 : HasDerivAt (fun s : ℝ => s ^ 5 / (5 * (1 - s ^ 2)))
        (((5 * t ^ 4) * (5 * (1 - t ^ 2)) - t ^ 5 * (-10 * t)) / (5 * (1 - t ^ 2)) ^ 2) t :=
      h5num.div h5den hden_ne
    have hpoly := (((hasDerivAt_id t).fun_add h3).fun_add h5).const_mul 2
    have hlog := log_ratio_hasDerivAt (by linarith) ht1
    exact (hpoly.fun_sub hlog).congr_deriv (by
      have h1mt2 : 1 - t ^ 2 ≠ 0 := ne_of_gt hden_pos
      field_simp [h1mt2]; ring)
  have hmono : MonotoneOn g (Set.Icc 0 z) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 z)
    · intro t ht
      exact (hderiv t ht.1 (lt_of_le_of_lt ht.2 hz1)).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact (hderiv t (le_of_lt ht.1) (lt_trans ht.2 hz1)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hderiv t (le_of_lt ht.1) (lt_trans ht.2 hz1)).deriv]
      positivity
  have h0z := hmono ⟨le_rfl, hz0⟩ ⟨hz0, le_rfl⟩ hz0
  simp only [g, add_zero, sub_zero, div_one, Real.log_one, zero_pow (by norm_num : 3 ≠ 0),
    zero_pow (by norm_num : 5 ≠ 0), zero_pow (by norm_num : 2 ≠ 0), zero_div, mul_zero] at h0z
  linarith

lemma log_two_ge : (693 / 1000 : ℝ) ≤ Real.log 2 := by
  have h := log_ratio_ge (z := 1 / 3) (by norm_num) (by norm_num)
  have h2 : (1 + (1 / 3 : ℝ)) / (1 - (1 / 3 : ℝ)) = 2 := by norm_num
  rw [h2] at h
  linarith

lemma log_two_le : Real.log 2 ≤ (694 / 1000 : ℝ) := by
  have h := log_ratio_le (z := 1 / 3) (by norm_num) (by norm_num)
  have h2 : (1 + (1 / 3 : ℝ)) / (1 - (1 / 3 : ℝ)) = 2 := by norm_num
  rw [h2] at h
  linarith

lemma log_ge_of_dyadic {x z lo : ℝ} {k : ℕ} (hx : x = (2 : ℝ) ^ k * ((1 + z) / (1 - z)))
    (hz0 : 0 ≤ z) (hz1 : z < 1)
    (hnum : lo ≤ (k : ℝ) * (693 / 1000 : ℝ) + 2 * (z + z ^ 3 / 3 + z ^ 5 / 5)) :
    lo ≤ Real.log x := by
  rw [hx, Real.log_mul (by positivity) (ne_of_gt (div_pos (by linarith) (by linarith))),
    Real.log_pow]
  have h1 : (k : ℝ) * (693 / 1000 : ℝ) ≤ (k : ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_left log_two_ge (Nat.cast_nonneg k)
  have h2 := log_ratio_ge hz0 hz1
  linarith

lemma log_le_of_dyadic {x z hi : ℝ} {k : ℕ} (hx : x = (2 : ℝ) ^ k * ((1 + z) / (1 - z)))
    (hz0 : 0 ≤ z) (hz1 : z < 1)
    (hnum : (k : ℝ) * (694 / 1000 : ℝ) + 2 * (z + z ^ 3 / 3 + z ^ 5 / (5 * (1 - z ^ 2))) ≤ hi) :
    Real.log x ≤ hi := by
  rw [hx, Real.log_mul (by positivity) (ne_of_gt (div_pos (by linarith) (by linarith))),
    Real.log_pow]
  have h1 : (k : ℝ) * Real.log 2 ≤ (k : ℝ) * (694 / 1000 : ℝ) :=
    mul_le_mul_of_nonneg_left log_two_le (Nat.cast_nonneg k)
  have h2 := log_ratio_le hz0 hz1
  linarith

/-! ### Section 2: Equilibrium existence, uniqueness, and bracketing -/

noncomputable def equilFn (a c d e α γ G : ℝ) : ℝ :=
  e * G + a * G * (d / c) * hill α γ G

lemma equilFn_strictMonoOn {a c d e α γ : ℝ} (ha : 0 < a) (hc : 0 < c) (hd : 0 < d)
    (he : 0 < e) (hα : 0 < α) (hγ : 0 < γ) :
    StrictMonoOn (equilFn a c d e α γ) (Set.Ici 0) := by
  intro x hx y hy hxy
  have hx0 : 0 ≤ x := hx
  have hy0 : 0 ≤ y := hy
  unfold equilFn
  have h1 : e * x < e * y := mul_lt_mul_of_pos_left hxy he
  have hhill_le : hill α γ x ≤ hill α γ y := hill_mono hα hγ hx0 (le_of_lt hxy)
  have hhill_nn : 0 ≤ hill α γ x := hill_nonneg hα hγ
  have h2 : a * x * (d / c) * hill α γ x ≤ a * y * (d / c) * hill α γ y := by
    have hdc : 0 < d / c := div_pos hd hc
    have hax : a * x * (d / c) ≤ a * y * (d / c) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_of_lt hxy) (le_of_lt ha)) (le_of_lt hdc)
    have hay_nn : 0 ≤ a * y * (d / c) := by positivity
    calc a * x * (d / c) * hill α γ x
        ≤ a * y * (d / c) * hill α γ x := mul_le_mul_of_nonneg_right hax hhill_nn
      _ ≤ a * y * (d / c) * hill α γ y := mul_le_mul_of_nonneg_left hhill_le hay_nn
  linarith

lemma equilibrium_unique (a b c d e α γ : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (he : 0 < e) (hα : 0 < α) (hγ : 0 < γ) :
    ∃! GbIb : ℝ × ℝ, IsPositiveEquilibrium a b c d e α γ GbIb := by
  let H := equilFn a c d e α γ
  have hcont : Continuous H := by
    unfold H equilFn
    exact (continuous_const.mul continuous_id).add
      (((continuous_const.mul continuous_id).mul continuous_const).mul (hill_continuousOn hα hγ))
  have h0 : H 0 = 0 := by simp [H, equilFn]
  have hM : b < H (b / e + 1) := by
    unfold H equilFn
    have hpos : 0 ≤ a * (b / e + 1) * (d / c) * hill α γ (b / e + 1) := by
      have h1 : 0 ≤ b / e + 1 := by positivity
      have h2 : 0 ≤ hill α γ (b / e + 1) := hill_nonneg hα hγ
      have h3 : 0 < d / c := div_pos hd hc
      positivity
    have he1 : e * (b / e + 1) = b + e := by field_simp [ne_of_gt he]
    linarith
  have hmem : b ∈ Set.Icc (H 0) (H (b / e + 1)) := ⟨by linarith, le_of_lt hM⟩
  have hle0 : (0 : ℝ) ≤ b / e + 1 := by positivity
  obtain ⟨Gb, hGb_mem, hGb_eq⟩ :=
    intermediate_value_Icc hle0 hcont.continuousOn hmem
  have hGb_pos : 0 < Gb := by
    by_contra h
    have h0' : Gb = 0 := le_antisymm (not_lt.mp h) hGb_mem.1
    rw [h0', h0] at hGb_eq
    linarith
  let Ib : ℝ := (d / c) * hill α γ Gb
  have hIb_pos : 0 < Ib := mul_pos (div_pos hd hc) (hill_pos hα hGb_pos)
  refine ⟨(Gb, Ib), ⟨hGb_pos, hIb_pos, ?_, ?_⟩, ?_⟩
  · have : e * Gb + a * Gb * Ib = b := by
      simpa [H, equilFn, Ib, mul_assoc] using hGb_eq
    linarith
  · simp only [Ib]; field_simp [ne_of_gt hc]; ring
  · rintro ⟨G', I'⟩ ⟨hG'p, hI'p, h1, h2⟩
    have hI'_eq : I' = (d / c) * hill α γ G' := by
      have : c * I' = d * hill α γ G' := by linarith
      field_simp [ne_of_gt hc]
      linarith
    have hHG' : H G' = b := by
      unfold H equilFn
      rw [hI'_eq] at h1
      linarith
    have hG_eq : G' = Gb :=
      (equilFn_strictMonoOn ha hc hd he hα hγ).injOn (le_of_lt hG'p) (le_of_lt hGb_pos)
        (hHG'.trans hGb_eq.symm)
    ext
    · exact hG_eq
    · simp only [hI'_eq, Ib, hG_eq]

lemma equilibrium_bracket {a b c d e α γ Gb Ib Gb_lo Gb_hi : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) (hα : 0 < α) (hγ : 0 < γ)
    (hEq : IsPositiveEquilibrium a b c d e α γ (Gb, Ib))
    (hlo0 : 0 < Gb_lo) (hhi0 : 0 < Gb_hi)
    (hHlo : equilFn a c d e α γ Gb_lo < b) (hHhi : b < equilFn a c d e α γ Gb_hi) :
    Gb_lo < Gb ∧ Gb < Gb_hi := by
  have hmono := equilFn_strictMonoOn ha hc hd he hα hγ
  have hHGb : equilFn a c d e α γ Gb = b := by
    unfold equilFn
    have hIb : Ib = (d / c) * hill α γ Gb := by
      have : c * Ib = d * hill α γ Gb := by linarith [hEq.2.2.2]
      field_simp [ne_of_gt hc]; linarith
    rw [hIb] at hEq
    linarith [hEq.2.2.1]
  constructor
  · by_contra h
    have hle : Gb ≤ Gb_lo := not_lt.mp h
    have : equilFn a c d e α γ Gb ≤ equilFn a c d e α γ Gb_lo :=
      hmono.monotoneOn (le_of_lt hEq.1) (le_of_lt hlo0) hle
    linarith
  · by_contra h
    have hle : Gb_hi ≤ Gb := not_lt.mp h
    have : equilFn a c d e α γ Gb_hi ≤ equilFn a c d e α γ Gb :=
      hmono.monotoneOn (le_of_lt hhi0) (le_of_lt hEq.1) hle
    linarith

/-! ### Section 3: Linear ODE comparison, global positivity, and 1-iterate invariant box -/

lemma ode_exp_upper_bound {f : ℝ → ℝ} {t0 M k : ℝ} (hk : 0 < k)
    (hcont : ContinuousOn f (Set.Ici t0))
    (hderiv : ∀ t : ℝ, t0 < t → ∃ f' : ℝ, HasDerivAt f f' t ∧ f' ≤ M - k * f t) :
    ∀ t : ℝ, t0 ≤ t → f t ≤ M / k + (f t0 - M / k) * Real.exp (-k * (t - t0)) := by
  let g : ℝ → ℝ := fun s => (f s - M / k) * Real.exp (k * (s - t0))
  have hanti : AntitoneOn g (Set.Ici t0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici t0)
    · have h1 : ContinuousOn (fun s => f s - M / k) (Set.Ici t0) :=
        hcont.sub continuousOn_const
      have h2 : ContinuousOn (fun s => Real.exp (k * (s - t0))) (Set.Ici t0) :=
        (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn
      exact h1.mul h2
    · intro t ht
      rw [interior_Ici] at ht
      obtain ⟨f', hf', _⟩ := hderiv t ht
      have h1 : HasDerivAt (fun s => f s - M / k) f' t :=
        (hf'.fun_sub (hasDerivAt_const t (M / k))).congr_deriv (by ring)
      have h2 : HasDerivAt (fun s => Real.exp (k * (s - t0)))
          (Real.exp (k * (t - t0)) * k) t := by
        have hlin : HasDerivAt (fun s => k * (s - t0)) k t :=
          (((hasDerivAt_id t).fun_sub (hasDerivAt_const t t0)).const_mul k).congr_deriv (by ring)
        exact hlin.exp
      exact (h1.fun_mul h2).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      obtain ⟨f', hf', hle⟩ := hderiv t ht
      have h1 : HasDerivAt (fun s => f s - M / k) f' t :=
        (hf'.fun_sub (hasDerivAt_const t (M / k))).congr_deriv (by ring)
      have h2 : HasDerivAt (fun s => Real.exp (k * (s - t0)))
          (Real.exp (k * (t - t0)) * k) t := by
        have hlin : HasDerivAt (fun s => k * (s - t0)) k t :=
          (((hasDerivAt_id t).fun_sub (hasDerivAt_const t t0)).const_mul k).congr_deriv (by ring)
        exact hlin.exp
      rw [(h1.fun_mul h2).deriv]
      have hexp_pos : 0 < Real.exp (k * (t - t0)) := Real.exp_pos _
      have hfac : f' * Real.exp (k * (t - t0)) + (f t - M / k) * (Real.exp (k * (t - t0)) * k) =
          (f' + k * f t - M) * Real.exp (k * (t - t0)) := by
        field_simp [ne_of_gt hk]; ring
      rw [hfac]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hexp_pos)
  intro t ht
  have hgt := hanti Set.self_mem_Ici ht ht
  simp only [g, sub_self, mul_zero, Real.exp_zero, mul_one] at hgt
  have hmul := mul_le_mul_of_nonneg_right hgt (le_of_lt (Real.exp_pos (-k * (t - t0))))
  rw [mul_assoc, ← Real.exp_add] at hmul
  have hzero : k * (t - t0) + -k * (t - t0) = 0 := by ring
  rw [hzero, Real.exp_zero, mul_one] at hmul
  linarith

lemma ode_exp_lower_bound {f : ℝ → ℝ} {t0 m k : ℝ} (hk : 0 < k)
    (hcont : ContinuousOn f (Set.Ici t0))
    (hderiv : ∀ t : ℝ, t0 < t → ∃ f' : ℝ, HasDerivAt f f' t ∧ m - k * f t ≤ f') :
    ∀ t : ℝ, t0 ≤ t → m / k + (f t0 - m / k) * Real.exp (-k * (t - t0)) ≤ f t := by
  have h := ode_exp_upper_bound (f := fun s => -f s) (t0 := t0) (M := -m) (k := k) hk
    hcont.neg (fun t ht => by
      obtain ⟨f', hf', hge⟩ := hderiv t ht
      exact ⟨-f', hf'.neg, by linarith⟩)
  intro t ht
  have h' := h t ht
  have heq : (-m) / k + (-f t0 - (-m) / k) * Real.exp (-k * (t - t0)) =
      -(m / k + (f t0 - m / k) * Real.exp (-k * (t - t0))) := by ring
  linarith

lemma ode_exp_growth_bound {w : ℝ → ℝ} {t0 K1 K2 : ℝ} (hK1 : 0 < K1)
    (hcont : ContinuousOn w (Set.Ici t0))
    (hderiv : ∀ t : ℝ, t0 < t → ∃ w' : ℝ, HasDerivAt w w' t ∧ w' ≤ K1 * w t + K2) :
    ∀ t : ℝ, t0 ≤ t → w t ≤ (w t0 + K2 / K1) * Real.exp (K1 * (t - t0)) - K2 / K1 := by
  let g : ℝ → ℝ := fun s => (w s + K2 / K1) * Real.exp (-K1 * (s - t0))
  have hanti : AntitoneOn g (Set.Ici t0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici t0)
    · exact (hcont.add continuousOn_const).mul
        (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn
    · intro t ht
      rw [interior_Ici] at ht
      obtain ⟨w', hw', _⟩ := hderiv t ht
      have h1 : HasDerivAt (fun s => w s + K2 / K1) w' t :=
        (hw'.fun_add (hasDerivAt_const t (K2 / K1))).congr_deriv (by ring)
      have h2 : HasDerivAt (fun s => Real.exp (-K1 * (s - t0)))
          (Real.exp (-K1 * (t - t0)) * (-K1)) t := by
        have hlin : HasDerivAt (fun s => -K1 * (s - t0)) (-K1) t :=
          (((hasDerivAt_id t).fun_sub (hasDerivAt_const t t0)).const_mul (-K1)).congr_deriv (by ring)
        exact hlin.exp
      exact (h1.fun_mul h2).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      obtain ⟨w', hw', hle⟩ := hderiv t ht
      have h1 : HasDerivAt (fun s => w s + K2 / K1) w' t :=
        (hw'.fun_add (hasDerivAt_const t (K2 / K1))).congr_deriv (by ring)
      have h2 : HasDerivAt (fun s => Real.exp (-K1 * (s - t0)))
          (Real.exp (-K1 * (t - t0)) * (-K1)) t := by
        have hlin : HasDerivAt (fun s => -K1 * (s - t0)) (-K1) t :=
          (((hasDerivAt_id t).fun_sub (hasDerivAt_const t t0)).const_mul (-K1)).congr_deriv (by ring)
        exact hlin.exp
      rw [(h1.fun_mul h2).deriv]
      have hfac : w' * Real.exp (-K1 * (t - t0)) +
            (w t + K2 / K1) * (Real.exp (-K1 * (t - t0)) * (-K1)) =
          (w' - K1 * w t - K2) * Real.exp (-K1 * (t - t0)) := by
        field_simp [ne_of_gt hK1]; ring
      rw [hfac]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt (Real.exp_pos _))
  intro t ht
  have hgt := hanti Set.self_mem_Ici ht ht
  simp only [g, sub_self, mul_zero, Real.exp_zero, mul_one] at hgt
  have hmul := mul_le_mul_of_nonneg_right hgt (le_of_lt (Real.exp_pos (K1 * (t - t0))))
  rw [mul_assoc, ← Real.exp_add] at hmul
  have hzero : -K1 * (t - t0) + K1 * (t - t0) = 0 := by ring
  rw [hzero, Real.exp_zero, mul_one] at hmul
  linarith

lemma solutions_positive {a b c d e α γ τ : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hα : 0 < α) (hγ : 0 < γ) (hτ : 0 < τ)
    {G I : ℝ → ℝ} (hsol : WindowSolution a b c d e α γ τ G I) :
    ∀ t : ℝ, 0 ≤ t → 0 < G t ∧ 0 < I t := by
  have hI_pos : ∀ t : ℝ, 0 ≤ t → 0 < I t := by
    have hcontI : ContinuousOn I (Set.Ici 0) :=
      hsol.2.1.mono (fun x hx => le_trans (by linarith : -τ ≤ 0) hx)
    have hlb := ode_exp_lower_bound (f := I) (t0 := 0) (m := 0) (k := c) hc hcontI
      (fun t ht => ⟨d * hill α γ (G (obs hsol t)) - c * I t, (obs_spec hsol ht).2, by
        have := hill_nonneg (x := G (obs hsol t)) hα hγ
        nlinarith⟩)
    intro t ht
    have h := hlb t ht
    have hI0 : 0 < I 0 := (hsol.2.2.1 0 ⟨by linarith, le_rfl⟩).2
    have hexp : 0 < I 0 * Real.exp (-c * t) := mul_pos hI0 (Real.exp_pos _)
    simp only [zero_div, sub_zero] at h
    linarith
  have hG_pos : ∀ t : ℝ, 0 ≤ t → 0 < G t := by
    by_contra h
    push Not at h
    obtain ⟨t1, ht1_nn, hGt1⟩ := h
    let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ G t ≤ 0}
    have hS_ne : S.Nonempty := ⟨t1, ht1_nn, hGt1⟩
    have hS_bdd : BddBelow S := ⟨0, fun t ht => ht.1⟩
    set t0 := sInf S
    have ht0_nn : 0 ≤ t0 := le_csInf hS_ne (fun t ht => ht.1)
    have hG_cont0 : ContinuousOn G (Set.Ici 0) :=
      hsol.1.mono (fun x hx => le_trans (by linarith : -τ ≤ 0) hx)
    have hG_pos_before : ∀ t : ℝ, 0 ≤ t → t < t0 → 0 < G t := by
      intro t ht0' htt0
      by_contra hle
      have hmem : t ∈ S := ⟨ht0', not_lt.mp hle⟩
      exact not_lt_of_ge (csInf_le hS_bdd hmem) htt0
    have hS_closed : IsClosed S :=
      hG_cont0.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Iic
    have ht0_mem : t0 ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have hG0_pos : 0 < G 0 := (hsol.2.2.1 0 ⟨by linarith, le_rfl⟩).1
    have ht0_pos : 0 < t0 := by
      by_contra h0
      have heq0 : t0 = 0 := le_antisymm (not_lt.mp h0) ht0_nn
      rw [heq0] at ht0_mem
      linarith [ht0_mem.2]
    have hGt0 : G t0 = 0 := by
      apply le_antisymm ht0_mem.2
      by_contra hneg
      push Not at hneg
      have hca : ContinuousWithinAt G (Set.Ici 0) t0 := hG_cont0 t0 ht0_nn
      have hcont_at : ContinuousAt G t0 := hca.continuousAt (Ici_mem_nhds ht0_pos)
      have hev := (tendsto_order.mp hcont_at.tendsto).2 0 hneg
      rw [Metric.eventually_nhds_iff] at hev
      obtain ⟨δ, hδ, hprop⟩ := hev
      let s := max 0 (t0 - δ / 2)
      have hs0 : 0 ≤ s := le_max_left _ _
      have hst0 : s < t0 := max_lt ht0_pos (by linarith)
      have hdist : dist s t0 < δ := by
        rw [Real.dist_eq, abs_of_neg (by linarith)]
        have : t0 - δ / 2 ≤ s := le_max_right _ _
        linarith
      have hGs_neg : G s < 0 := hprop hdist
      have hGs_pos : 0 < G s := hG_pos_before s hs0 hst0
      linarith
    have hd := hsol.2.2.2.1 t0 ht0_pos
    rw [hGt0] at hd
    simp only [mul_zero, sub_zero, zero_mul] at hd
    -- Since `G' t0 = b > 0` and `G t0 = 0`, for `t < t0` close to `t0` we get `G t < 0`!
    rw [hasDerivAt_iff_tendsto_slope] at hd
    have hball := Metric.tendsto_nhds.mp hd (b / 2) (by linarith)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hball
    obtain ⟨δ, hδ, hprop⟩ := hball
    let s := max 0 (t0 - δ / 2)
    have hs0 : 0 ≤ s := le_max_left _ _
    have hst0 : s < t0 := max_lt ht0_pos (by linarith)
    have hdist : dist s t0 < δ := by
      rw [Real.dist_eq, abs_of_neg (by linarith)]
      have : t0 - δ / 2 ≤ s := le_max_right _ _
      linarith
    have hslope := hprop hdist (Set.mem_compl_singleton_iff.mpr (ne_of_lt hst0))
    rw [slope_def_field, hGt0, sub_zero, Real.dist_eq] at hslope
    have hgt : b / 2 < G s / (s - t0) := by
      have := (abs_lt.mp hslope).1; linarith
    have hGs_pos : 0 < G s := hG_pos_before s hs0 hst0
    have hdiv_neg : G s / (s - t0) < 0 := div_neg_of_pos_of_neg hGs_pos (by linarith)
    linarith
  intro t ht
  exact ⟨hG_pos t ht, hI_pos t ht⟩

lemma eventual_upper_of_exp_decay {f : ℝ → ℝ} {t0 L B k : ℝ} (hk : 0 < k) (hLB : L < B)
    (hbound : ∀ t : ℝ, t0 ≤ t → f t ≤ L + (f t0 - L) * Real.exp (-k * (t - t0))) :
    ∃ T : ℝ, t0 ≤ T ∧ ∀ t : ℝ, T ≤ t → f t ≤ B := by
  by_cases h0 : f t0 ≤ L
  · refine ⟨t0, le_rfl, fun t ht => ?_⟩
    have h := hbound t ht
    have : (f t0 - L) * Real.exp (-k * (t - t0)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt (Real.exp_pos _))
    linarith
  · push Not at h0
    let D := (Real.log ((f t0 - L) / (B - L)) + 1) / k
    refine ⟨t0 + max D 0, by linarith [le_max_right D 0], fun t ht => ?_⟩
    have ht0 : t0 ≤ t := by linarith [le_max_right D 0]
    have h := hbound t ht0
    have hkdt : Real.log ((f t0 - L) / (B - L)) < k * (t - t0) := by
      have hD : D ≤ t - t0 := by linarith [le_max_left D 0]
      have h1 : k * D ≤ k * (t - t0) := mul_le_mul_of_nonneg_left hD (le_of_lt hk)
      have h2 : k * D = Real.log ((f t0 - L) / (B - L)) + 1 := by
        simp only [D]; field_simp [ne_of_gt hk]
      linarith
    have hexp_lt : Real.exp (-k * (t - t0)) < (B - L) / (f t0 - L) := by
      have hpos1 : 0 < (f t0 - L) / (B - L) := div_pos (by linarith) (by linarith)
      have h1 : (f t0 - L) / (B - L) < Real.exp (k * (t - t0)) := by
        rw [← Real.exp_log hpos1]
        exact Real.exp_lt_exp.mpr hkdt
      have hneg_eq : -k * (t - t0) = -(k * (t - t0)) := by ring
      rw [hneg_eq, Real.exp_neg]
      have h2 := inv_strictAnti₀ hpos1 h1
      simpa [inv_div] using h2
    have hmul := mul_lt_mul_of_pos_left hexp_lt (by linarith : 0 < f t0 - L)
    rw [mul_div_cancel₀ _ (ne_of_gt (by linarith : 0 < f t0 - L))] at hmul
    linarith

lemma eventual_lower_of_exp_decay {f : ℝ → ℝ} {t0 L B k : ℝ} (hk : 0 < k) (hBL : B < L)
    (hbound : ∀ t : ℝ, t0 ≤ t → L + (f t0 - L) * Real.exp (-k * (t - t0)) ≤ f t) :
    ∃ T : ℝ, t0 ≤ T ∧ ∀ t : ℝ, T ≤ t → B ≤ f t := by
  have h := eventual_upper_of_exp_decay (f := fun s => -f s) (t0 := t0) (L := -L) (B := -B)
    (k := k) hk (by linarith) (fun t ht => by linarith [hbound t ht])
  obtain ⟨T, hT, hprop⟩ := h
  exact ⟨T, hT, fun t ht => by linarith [hprop t ht]⟩

lemma eventual_invariant_box {a b c d e α γ τ Imax Gmin Imin Gmax : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) (hα : 0 < α)
    (hγ : 0 < γ) (hτ : 0 < τ)
    (hImax : d / c < Imax)
    (hGmin_pos : 0 < Gmin) (hGmin : Gmin < b / (e + a * Imax))
    (hImin_pos : 0 < Imin) (hImin : Imin < (d / c) * hill α γ Gmin)
    (hGmax : b / (e + a * Imin) < Gmax)
    {G I : ℝ → ℝ} (hsol : WindowSolution a b c d e α γ τ G I) :
    ∃ T : ℝ, 0 < T ∧ ∀ t : ℝ, T ≤ t →
      Gmin ≤ G t ∧ G t ≤ Gmax ∧ Imin ≤ I t ∧ I t ≤ Imax := by
  have hpos := solutions_positive hb hc hd hα hγ hτ hsol
  -- Step 1: `I t ≤ Imax` eventually
  have hI_ub := ode_exp_upper_bound (f := I) (t0 := 0) (M := d) (k := c) hc
    (hsol.2.1.mono (fun x hx => by have : 0 ≤ x := hx; show -τ ≤ x; linarith))
    (fun t ht => ⟨d * hill α γ (G (obs hsol t)) - c * I t, (obs_spec hsol ht).2, by
      have := hill_lt_one (x := G (obs hsol t)) hα hγ; nlinarith⟩)
  obtain ⟨T1, hT1_nn, hI_le⟩ := eventual_upper_of_exp_decay hc hImax hI_ub
  -- Step 2: `Gmin ≤ G t` eventually
  have hG_lb := ode_exp_lower_bound (f := G) (t0 := T1) (m := b) (k := e + a * Imax)
    (by have : 0 < Imax := lt_trans (div_pos hd hc) hImax; positivity)
    (hsol.1.mono (fun x hx => by have : T1 ≤ x := hx; show -τ ≤ x; linarith))
    (fun t ht => ⟨b - e * G t - a * G t * I t, hsol.2.2.2.1 t (lt_of_le_of_lt hT1_nn ht), by
      have hGp : 0 < G t := (hpos t (le_trans hT1_nn (le_of_lt ht))).1
      have hIle : I t ≤ Imax := hI_le t (le_of_lt ht)
      have hmul : a * G t * I t ≤ a * G t * Imax :=
        mul_le_mul_of_nonneg_left hIle (mul_nonneg (le_of_lt ha) (le_of_lt hGp))
      linarith⟩)
  obtain ⟨T2, hT2_ge, hG_ge⟩ := eventual_lower_of_exp_decay
    (by have : 0 < Imax := lt_trans (div_pos hd hc) hImax; positivity) hGmin hG_lb
  -- Step 3: `Imin ≤ I t` eventually
  have hI_lb := ode_exp_lower_bound (f := I) (t0 := T2 + τ) (m := d * hill α γ Gmin) (k := c) hc
    (hsol.2.1.mono (fun x hx => by have : T2 + τ ≤ x := hx; show -τ ≤ x; linarith))
    (fun t ht => ⟨d * hill α γ (G (obs hsol t)) - c * I t,
      (obs_spec hsol (s := t) (by linarith)).2, by
        have hGm : Gmin ≤ G (obs hsol t) := hG_ge (obs hsol t) (by linarith [(obs_spec hsol (s := t) (by linarith)).1.1])
        have hhm : hill α γ Gmin ≤ hill α γ (G (obs hsol t)) :=
          hill_mono hα hγ (le_of_lt hGmin_pos) hGm
        nlinarith⟩)
  obtain ⟨T3, hT3_ge, hI_ge⟩ := eventual_lower_of_exp_decay hc
    (by rw [mul_div_right_comm]; exact hImin) hI_lb
  -- Step 4: `G t ≤ Gmax` eventually
  have hG_ub := ode_exp_upper_bound (f := G) (t0 := T3) (M := b) (k := e + a * Imin)
    (by positivity)
    (hsol.1.mono (fun x hx => by have : T3 ≤ x := hx; show -τ ≤ x; linarith))
    (fun t ht => ⟨b - e * G t - a * G t * I t, hsol.2.2.2.1 t (by linarith), by
      have hGp : 0 < G t := (hpos t (by linarith)).1
      have hIge : Imin ≤ I t := hI_ge t (le_of_lt ht)
      have hmul : a * G t * Imin ≤ a * G t * I t :=
        mul_le_mul_of_nonneg_left hIge (mul_nonneg (le_of_lt ha) (le_of_lt hGp))
      linarith⟩)
  obtain ⟨T4, hT4_ge, hG_le⟩ := eventual_upper_of_exp_decay (by positivity) hGmax hG_ub
  refine ⟨T4 + 1, by linarith, fun t ht =>
    ⟨hG_ge t (by linarith), hG_le t (by linarith), hI_ge t (by linarith), hI_le t (by linarith)⟩⟩

/-! ### Section 4: Log-transformed system `(u, v)`, `phi`/`psi` derivatives and secant bounds -/

noncomputable def phiFn (b Gb u : ℝ) : ℝ :=
  (b / Gb) * (1 - Real.exp (-u))

noncomputable def hLog (α γ Gb u : ℝ) : ℝ :=
  hill α γ (Gb * Real.exp u)

noncomputable def psiFn (d α γ Gb u : ℝ) : ℝ :=
  d * (hLog α γ Gb u - hill α γ Gb)

lemma hLog_eq_logistic {α γ Gb u : ℝ} (hα : 0 < α) (hGb : 0 < Gb) :
    hLog α γ Gb u = 1 / (1 + (α / Gb) ^ γ * Real.exp (-γ * u)) := by
  unfold hLog
  have hx : 0 < Gb * Real.exp u := mul_pos hGb (Real.exp_pos u)
  rw [hill_of_pos hx]
  have h1 : (Gb * Real.exp u) ^ γ = Gb ^ γ * Real.exp (γ * u) := by
    rw [Real.mul_rpow (le_of_lt hGb) (le_of_lt (Real.exp_pos u)), ← Real.exp_mul]
    ring_nf
  have h2 : (α / Gb) ^ γ = α ^ γ / Gb ^ γ := Real.div_rpow (le_of_lt hα) (le_of_lt hGb) γ
  rw [h1, h2]
  have hGbp : Gb ^ γ ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hGb γ)
  have hexp_p : Real.exp (γ * u) ≠ 0 := ne_of_gt (Real.exp_pos _)
  have hneg : Real.exp (-γ * u) = (Real.exp (γ * u))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  rw [hneg]
  have hden1 : α ^ γ + Gb ^ γ * Real.exp (γ * u) ≠ 0 := by
    have := Real.rpow_pos_of_pos hα γ
    have := Real.rpow_pos_of_pos hGb γ
    have := Real.exp_pos (γ * u)
    positivity
  have hden2 : 1 + α ^ γ / Gb ^ γ * (Real.exp (γ * u))⁻¹ ≠ 0 := by
    have := Real.rpow_pos_of_pos hα γ
    have := Real.rpow_pos_of_pos hGb γ
    have := Real.exp_pos (γ * u)
    positivity
  field_simp [hGbp, hexp_p, hden1, hden2]
  ring

lemma hLog_hasDerivAt {α γ Gb : ℝ} (hα : 0 < α) (hGb : 0 < Gb) (u : ℝ) :
    HasDerivAt (hLog α γ Gb) (γ * hLog α γ Gb u * (1 - hLog α γ Gb u)) u := by
  have heq : hLog α γ Gb = fun s => 1 / (1 + (α / Gb) ^ γ * Real.exp (-γ * s)) :=
    funext (fun s => hLog_eq_logistic hα hGb)
  rw [heq]
  set A := (α / Gb) ^ γ
  have hA : 0 < A := Real.rpow_pos_of_pos (div_pos hα hGb) γ
  have hden_pos : 0 < 1 + A * Real.exp (-γ * u) := by positivity
  have hlin : HasDerivAt (fun s : ℝ => -γ * s) (-γ) u :=
    ((hasDerivAt_id u).const_mul (-γ)).congr_deriv (by ring)
  have hden : HasDerivAt (fun s : ℝ => 1 + A * Real.exp (-γ * s))
      (A * (Real.exp (-γ * u) * (-γ))) u :=
    ((hasDerivAt_const u (1 : ℝ)).fun_add (hlin.exp.const_mul A)).congr_deriv (by ring)
  have hdiv : HasDerivAt (fun s : ℝ => 1 / (1 + A * Real.exp (-γ * s)))
      ((0 * (1 + A * Real.exp (-γ * u)) - 1 * (A * (Real.exp (-γ * u) * (-γ)))) /
        (1 + A * Real.exp (-γ * u)) ^ 2) u :=
    (hasDerivAt_const u (1 : ℝ)).div hden (ne_of_gt hden_pos)
  exact hdiv.congr_deriv (by
    have hdne : 1 + A * Real.exp (-γ * u) ≠ 0 := ne_of_gt hden_pos
    field_simp [hdne]; ring)

lemma psiFn_hasDerivAt {d α γ Gb : ℝ} (hα : 0 < α) (hGb : 0 < Gb) (u : ℝ) :
    HasDerivAt (psiFn d α γ Gb) (d * γ * hLog α γ Gb u * (1 - hLog α γ Gb u)) u := by
  have h := ((hLog_hasDerivAt (α := α) (γ := γ) (Gb := Gb) hα hGb u).sub_const (hill α γ Gb)).const_mul d
  exact h.congr_deriv (by ring)

lemma psiFn_continuous {d α γ Gb : ℝ} (hα : 0 < α) (hGb : 0 < Gb) :
    Continuous (psiFn d α γ Gb) :=
  continuous_iff_continuousAt.mpr (fun u => (psiFn_hasDerivAt (d := d) hα hGb u).continuousAt)

lemma psiFn_deriv_bounds {d α γ Gb : ℝ} (hd : 0 < d) (hα : 0 < α) (hγ : 0 < γ) (hGb : 0 < Gb)
    (u : ℝ) :
    0 ≤ d * γ * hLog α γ Gb u * (1 - hLog α γ Gb u) ∧
      d * γ * hLog α γ Gb u * (1 - hLog α γ Gb u) ≤ d * γ / 4 := by
  have h0 : 0 < hLog α γ Gb u := hill_pos hα (mul_pos hGb (Real.exp_pos u))
  have h1 : hLog α γ Gb u < 1 := hill_lt_one hα hγ
  have hdγ : 0 < d * γ := mul_pos hd hγ
  constructor
  · exact mul_nonneg (mul_nonneg (le_of_lt hdγ) (le_of_lt h0)) (by linarith)
  · have hq : hLog α γ Gb u * (1 - hLog α γ Gb u) ≤ 1 / 4 := by
      nlinarith [sq_nonneg (hLog α γ Gb u - 1 / 2)]
    have hmul := mul_le_mul_of_nonneg_left hq (le_of_lt hdγ)
    linarith

lemma psiFn_lipschitz {d α γ Gb : ℝ} (hd : 0 < d) (hα : 0 < α) (hγ : 0 < γ) (hGb : 0 < Gb)
    (x y : ℝ) :
    |psiFn d α γ Gb x - psiFn d α γ Gb y| ≤ (d * γ / 4) * |x - y| := by
  by_cases hxy : x = y
  · subst hxy; simp
  · have hstep : ∀ a b : ℝ, a < b →
        0 ≤ psiFn d α γ Gb b - psiFn d α γ Gb a ∧
          psiFn d α γ Gb b - psiFn d α γ Gb a ≤ (d * γ / 4) * (b - a) := by
      intro a b hab
      obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (psiFn d α γ Gb)
        (fun s => d * γ * hLog α γ Gb s * (1 - hLog α γ Gb s)) hab
        (psiFn_continuous hα hGb).continuousOn
        (fun s _ => psiFn_hasDerivAt hα hGb s)
      have hb := psiFn_deriv_bounds hd hα hγ hGb c
      have hsub : psiFn d α γ Gb b - psiFn d α γ Gb a =
          (d * γ * hLog α γ Gb c * (1 - hLog α γ Gb c)) * (b - a) := by
        rw [hc, div_mul_cancel₀ _ (ne_of_gt (sub_pos.mpr hab))]
      rw [hsub]
      exact ⟨mul_nonneg hb.1 (le_of_lt (sub_pos.mpr hab)),
        mul_le_mul_of_nonneg_right hb.2 (le_of_lt (sub_pos.mpr hab))⟩
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · obtain ⟨hnn, hle⟩ := hstep x y hlt
      rw [abs_sub_comm, abs_of_nonneg hnn, abs_sub_comm, abs_of_pos (sub_pos.mpr hlt)]
      exact hle
    · obtain ⟨hnn, hle⟩ := hstep y x hgt
      rw [abs_of_nonneg hnn, abs_of_pos (sub_pos.mpr hgt)]
      exact hle

lemma phiFn_secant_bounds {b Gb umin umax u : ℝ} (hb : 0 < b) (hGb : 0 < Gb)
    (humin : umin < 0) (humax : 0 < umax) (hu1 : umin ≤ u) (hu2 : u ≤ umax) (hu : u ≠ 0) :
    (b / Gb) * ((1 - Real.exp (-umax)) / umax) ≤ phiFn b Gb u / u ∧
      phiFn b Gb u / u ≤ (b / Gb) * ((1 - Real.exp (-umin)) / umin) := by
  -- Convexity of `s ↦ exp(-s)` implies `s ↦ (exp(-s) - 1) / s` is monotone, so `(1 - exp(-s))/s` is antitone.
  have hconv : ConvexOn ℝ Set.univ (fun s : ℝ => Real.exp (-s)) := by
    refine ⟨convex_univ, fun x _ y _ p q hp hq hpq => ?_⟩
    have h := convexOn_exp.2 (Set.mem_univ (-x)) (Set.mem_univ (-y)) hp hq hpq
    simp only [smul_eq_mul] at h ⊢
    have harg : -(p * x + q * y) = p * (-x) + q * (-y) := by ring
    rw [harg]
    exact h
  have hlo : (1 - Real.exp (-umax)) / umax ≤ (1 - Real.exp (-u)) / u := by
    have h := hconv.secant_mono (Set.mem_univ 0) (Set.mem_univ u) (Set.mem_univ umax)
      hu (ne_of_gt humax) hu2
    simp only [neg_zero, Real.exp_zero, sub_zero] at h
    have h1 : (Real.exp (-u) - 1) / u = -((1 - Real.exp (-u)) / u) := by ring
    have h2 : (Real.exp (-umax) - 1) / umax = -((1 - Real.exp (-umax)) / umax) := by ring
    linarith
  have hhi : (1 - Real.exp (-u)) / u ≤ (1 - Real.exp (-umin)) / umin := by
    have h := hconv.secant_mono (Set.mem_univ 0) (Set.mem_univ umin) (Set.mem_univ u)
      (ne_of_lt humin) hu hu1
    simp only [neg_zero, Real.exp_zero, sub_zero] at h
    have h1 : (Real.exp (-umin) - 1) / umin = -((1 - Real.exp (-umin)) / umin) := by ring
    have h2 : (Real.exp (-u) - 1) / u = -((1 - Real.exp (-u)) / u) := by ring
    linarith
  have hcoef : 0 < b / Gb := div_pos hb hGb
  simp only [phiFn, mul_div_assoc]
  exact ⟨mul_le_mul_of_nonneg_left hlo (le_of_lt hcoef),
    mul_le_mul_of_nonneg_left hhi (le_of_lt hcoef)⟩

lemma hLog_convexOn_left {α γ Gb : ℝ} (hα : 0 < α) (hγ : 0 < γ) (hGb : 0 < Gb) :
    ConvexOn ℝ (Set.Iic (Real.log (α / Gb))) (hLog α γ Gb) := by
  let u0 := Real.log (α / Gb)
  apply convexOn_of_deriv2_nonneg (convex_Iic u0)
  · exact (continuous_iff_continuousAt.mpr (fun u => (hLog_hasDerivAt hα hGb u).continuousAt)).continuousOn
  · intro u _; exact (hLog_hasDerivAt hα hGb u).differentiableAt.differentiableWithinAt
  · intro u _
    have hd1 : deriv (hLog α γ Gb) = fun s => γ * hLog α γ Gb s * (1 - hLog α γ Gb s) :=
      funext (fun s => (hLog_hasDerivAt hα hGb s).deriv)
    rw [hd1]
    have hd := ((hLog_hasDerivAt (α := α) (γ := γ) (Gb := Gb) hα hGb u).const_mul γ).fun_mul
      ((hLog_hasDerivAt (α := α) (γ := γ) (Gb := Gb) hα hGb u).const_sub 1)
    exact hd.differentiableAt.differentiableWithinAt
  · intro u hu
    rw [interior_Iic] at hu
    have hd1 : deriv (hLog α γ Gb) = fun s => γ * hLog α γ Gb s * (1 - hLog α γ Gb s) :=
      funext (fun s => (hLog_hasDerivAt hα hGb s).deriv)
    have hd2 : HasDerivAt (fun s => γ * hLog α γ Gb s * (1 - hLog α γ Gb s))
        (γ ^ 2 * hLog α γ Gb u * (1 - hLog α γ Gb u) * (1 - 2 * hLog α γ Gb u)) u := by
      have h := ((hLog_hasDerivAt (α := α) (γ := γ) (Gb := Gb) hα hGb u).const_mul γ).fun_mul
        ((hLog_hasDerivAt (α := α) (γ := γ) (Gb := Gb) hα hGb u).const_sub 1)
      exact h.congr_deriv (by ring)
    rw [Function.iterate_succ_apply', Function.iterate_one, hd1, hd2.deriv]
    have h0 : 0 < hLog α γ Gb u := hill_pos hα (mul_pos hGb (Real.exp_pos u))
    have h1 : hLog α γ Gb u < 1 := hill_lt_one hα hγ
    have hhalf : hLog α γ Gb u ≤ 1 / 2 := by
      rw [hLog_eq_logistic hα hGb]
      have hle : 1 ≤ (α / Gb) ^ γ * Real.exp (-γ * u) := by
        have h1' : Real.exp (γ * u) ≤ (α / Gb) ^ γ := by
          have : u ≤ Real.log (α / Gb) := le_of_lt hu
          have hexp : Real.exp u ≤ α / Gb := by
            rw [← Real.exp_log (div_pos hα hGb)]
            exact Real.exp_le_exp.mpr this
          have hrp := Real.rpow_le_rpow (le_of_lt (Real.exp_pos u)) hexp (le_of_lt hγ)
          rwa [← Real.exp_mul, mul_comm] at hrp
        have hmul := mul_le_mul_of_nonneg_right h1' (le_of_lt (Real.exp_pos (-γ * u)))
        rw [← Real.exp_add] at hmul
        have hz : γ * u + -γ * u = 0 := by ring
        rwa [hz, Real.exp_zero] at hmul
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    exact mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg γ) (le_of_lt h0)) (by linarith)) (by linarith)

lemma hLog_concaveOn_right {α γ Gb : ℝ} (hα : 0 < α) (hγ : 0 < γ) (hGb : 0 < Gb) :
    ConcaveOn ℝ (Set.Ici (Real.log (α / Gb))) (hLog α γ Gb) := by
  let u0 := Real.log (α / Gb)
  apply concaveOn_of_deriv2_nonpos (convex_Ici u0)
  · exact (continuous_iff_continuousAt.mpr (fun u => (hLog_hasDerivAt hα hGb u).continuousAt)).continuousOn
  · intro u _; exact (hLog_hasDerivAt hα hGb u).differentiableAt.differentiableWithinAt
  · intro u _
    have hd1 : deriv (hLog α γ Gb) = fun s => γ * hLog α γ Gb s * (1 - hLog α γ Gb s) :=
      funext (fun s => (hLog_hasDerivAt hα hGb s).deriv)
    rw [hd1]
    have hd := ((hLog_hasDerivAt (α := α) (γ := γ) (Gb := Gb) hα hGb u).const_mul γ).fun_mul
      ((hLog_hasDerivAt (α := α) (γ := γ) (Gb := Gb) hα hGb u).const_sub 1)
    exact hd.differentiableAt.differentiableWithinAt
  · intro u hu
    rw [interior_Ici] at hu
    have hd1 : deriv (hLog α γ Gb) = fun s => γ * hLog α γ Gb s * (1 - hLog α γ Gb s) :=
      funext (fun s => (hLog_hasDerivAt hα hGb s).deriv)
    have hd2 : HasDerivAt (fun s => γ * hLog α γ Gb s * (1 - hLog α γ Gb s))
        (γ ^ 2 * hLog α γ Gb u * (1 - hLog α γ Gb u) * (1 - 2 * hLog α γ Gb u)) u := by
      have h := ((hLog_hasDerivAt (α := α) (γ := γ) (Gb := Gb) hα hGb u).const_mul γ).fun_mul
        ((hLog_hasDerivAt (α := α) (γ := γ) (Gb := Gb) hα hGb u).const_sub 1)
      exact h.congr_deriv (by ring)
    rw [Function.iterate_succ_apply', Function.iterate_one, hd1, hd2.deriv]
    have h0 : 0 < hLog α γ Gb u := hill_pos hα (mul_pos hGb (Real.exp_pos u))
    have h1 : hLog α γ Gb u < 1 := hill_lt_one hα hγ
    have hhalf : 1 / 2 ≤ hLog α γ Gb u := by
      rw [hLog_eq_logistic hα hGb]
      have hge : (α / Gb) ^ γ * Real.exp (-γ * u) ≤ 1 := by
        have h1' : (α / Gb) ^ γ ≤ Real.exp (γ * u) := by
          have : Real.log (α / Gb) ≤ u := le_of_lt hu
          have hexp : α / Gb ≤ Real.exp u := by
            rw [← Real.exp_log (div_pos hα hGb)]
            exact Real.exp_le_exp.mpr this
          have hrp := Real.rpow_le_rpow (le_of_lt (div_pos hα hGb)) hexp (le_of_lt hγ)
          rwa [← Real.exp_mul, mul_comm] at hrp
        have hmul := mul_le_mul_of_nonneg_right h1' (le_of_lt (Real.exp_pos (-γ * u)))
        rw [← Real.exp_add] at hmul
        have hz : γ * u + -γ * u = 0 := by ring
        rwa [hz, Real.exp_zero] at hmul
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith
    exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (mul_nonneg (sq_nonneg γ) (le_of_lt h0)) (by linarith)) (by linarith)

lemma psiFn_secant_lower {d α γ Gb umin umax m u : ℝ}
    (hd : 0 < d) (hα : 0 < α) (hγ : 0 < γ) (hGb : 0 < Gb) (hGb_lt : Gb < α)
    (humin : umin < 0) (humax : Real.log (α / Gb) < umax)
    (hu1 : umin ≤ u) (hu2 : u ≤ umax) (hu : u ≠ 0)
    (hm_min : m ≤ psiFn d α γ Gb umin / umin)
    (hm_max : m ≤ psiFn d α γ Gb umax / umax) :
    m ≤ psiFn d α γ Gb u / u := by
  let u0 := Real.log (α / Gb)
  have hu0_pos : 0 < u0 := Real.log_pos (by rw [one_lt_div hGb]; exact hGb_lt)
  have hconv := hLog_convexOn_left (α := α) (γ := γ) (Gb := Gb) hα hγ hGb
  have hconc := hLog_concaveOn_right (α := α) (γ := γ) (Gb := Gb) hα hγ hGb
  have hpsi_eq : ∀ s : ℝ, psiFn d α γ Gb s / s =
      d * ((hLog α γ Gb s - hLog α γ Gb 0) / (s - 0)) := by
    intro s
    simp [psiFn, hLog, mul_div_assoc]
  have hslope_u0 : psiFn d α γ Gb umin / umin ≤ psiFn d α γ Gb u0 / u0 := by
    rw [hpsi_eq, hpsi_eq]
    apply mul_le_mul_of_nonneg_left _ (le_of_lt hd)
    exact hconv.secant_mono (show (0 : ℝ) ∈ Set.Iic u0 from le_of_lt hu0_pos)
      (show umin ∈ Set.Iic u0 from le_of_lt (lt_trans humin hu0_pos)) Set.self_mem_Iic
      (ne_of_lt humin) (ne_of_gt hu0_pos) (le_of_lt (lt_trans humin hu0_pos))
  by_cases hle : u ≤ u0
  · have hmono := hconv.secant_mono (show (0 : ℝ) ∈ Set.Iic u0 from le_of_lt hu0_pos)
      (show umin ∈ Set.Iic u0 from le_of_lt (lt_trans humin hu0_pos)) (show u ∈ Set.Iic u0 from hle)
      (ne_of_lt humin) hu hu1
    have h1 := mul_le_mul_of_nonneg_left hmono (le_of_lt hd)
    rw [← hpsi_eq, ← hpsi_eq] at h1
    exact le_trans hm_min h1
  · push Not at hle
    -- `u0 < u ≤ umax`: write `u = (1 - lam) * u0 + lam * umax` and use concavity on `[u0, umax]`.
    have hu_pos : 0 < u := lt_trans hu0_pos hle
    set lam := (u - u0) / (umax - u0)
    have hden : 0 < umax - u0 := by linarith
    have hlam0 : 0 ≤ lam := div_nonneg (by linarith) (le_of_lt hden)
    have hlam1 : lam ≤ 1 := (div_le_one hden).mpr (by linarith)
    have hcomb : (1 - lam) * u0 + lam * umax = u := by
      simp only [lam]; field_simp [ne_of_gt hden]; ring
    have hconc_ineq := hconc.2 Set.self_mem_Ici
      (show umax ∈ Set.Ici (Real.log (α / Gb)) from le_of_lt humax) (by linarith : 0 ≤ 1 - lam) hlam0 (by ring)
    simp only [smul_eq_mul] at hconc_ineq
    rw [hcomb] at hconc_ineq
    have hpsi_comb : (1 - lam) * psiFn d α γ Gb u0 + lam * psiFn d α γ Gb umax ≤
        psiFn d α γ Gb u := by
      unfold psiFn
      nlinarith
    have hmu0 : m * u0 ≤ psiFn d α γ Gb u0 :=
      (le_div_iff₀ hu0_pos).mp (le_trans hm_min hslope_u0)
    have hmumax : m * umax ≤ psiFn d α γ Gb umax :=
      (le_div_iff₀ (lt_trans hu0_pos humax)).mp hm_max
    have hmu : m * u ≤ psiFn d α γ Gb u := by
      calc m * u = (1 - lam) * (m * u0) + lam * (m * umax) := by rw [← hcomb]; ring
        _ ≤ (1 - lam) * psiFn d α γ Gb u0 + lam * psiFn d α γ Gb umax := by
            have h1 : (1 - lam) * (m * u0) ≤ (1 - lam) * psiFn d α γ Gb u0 :=
              mul_le_mul_of_nonneg_left hmu0 (by linarith)
            have h2 : lam * (m * umax) ≤ lam * psiFn d α γ Gb umax :=
              mul_le_mul_of_nonneg_left hmumax hlam0
            linarith
        _ ≤ psiFn d α γ Gb u := hpsi_comb
    exact (le_div_iff₀ hu_pos).mpr hmu

/-! ### Section 5: The 4-term Lyapunov–Krasovskii functional and exact dissipation bound -/

noncomputable def lkVal (a d α γ τ Gb q R tbase : ℝ) (u v u' : ℝ → ℝ) (t : ℝ) : ℝ :=
  (∫ s in (0 : ℝ)..(u t), psiFn d α γ Gb s) - q * u t * v t + (a / 2) * v t ^ 2 +
    R * (((∫ s in tbase..t, s * u' s ^ 2) - (∫ s in tbase..(t - τ), s * u' s ^ 2)) -
      (t - τ) * ((∫ s in tbase..t, u' s ^ 2) - (∫ s in tbase..(t - τ), u' s ^ 2)))

lemma integral_hasDerivAt_of_continuousOn_Ici {f : ℝ → ℝ} {a x : ℝ}
    (hcont : ContinuousOn f (Set.Ici a)) (hax : a < x) :
    HasDerivAt (fun y => ∫ s in a..y, f s) (f x) x :=
  intervalIntegral.integral_hasDerivAt_right
    ((hcont.mono (by intro s hs; rw [Set.uIcc_of_le (le_of_lt hax)] at hs; exact hs.1)).intervalIntegrable)
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi (hcont.mono Set.Ioi_subset_Ici_self) x hax)
    (hcont.continuousAt (Ici_mem_nhds hax))

lemma lk_int_part_eq {τ tbase t : ℝ} {u' : ℝ → ℝ}
    (hcont : ContinuousOn u' (Set.Ici tbase)) (htbase : tbase ≤ t - τ) (hτ : 0 < τ) :
    ((∫ s in tbase..t, s * u' s ^ 2) - (∫ s in tbase..(t - τ), s * u' s ^ 2)) -
      (t - τ) * ((∫ s in tbase..t, u' s ^ 2) - (∫ s in tbase..(t - τ), u' s ^ 2)) =
    ∫ s in (t - τ)..t, (s - (t - τ)) * u' s ^ 2 := by
  have hint1 : IntervalIntegrable (fun s => s * u' s ^ 2) MeasureTheory.volume tbase (t - τ) :=
    ((continuousOn_id.mul (hcont.pow 2)).mono (by
      intro s hs; rw [Set.uIcc_of_le htbase] at hs; exact hs.1)).intervalIntegrable
  have hint2 : IntervalIntegrable (fun s => s * u' s ^ 2) MeasureTheory.volume (t - τ) t :=
    ((continuousOn_id.mul (hcont.pow 2)).mono (by
      intro s hs; rw [Set.uIcc_of_le (by linarith)] at hs; exact le_trans htbase hs.1)).intervalIntegrable
  have hint3 : IntervalIntegrable (fun s => u' s ^ 2) MeasureTheory.volume tbase (t - τ) :=
    ((hcont.pow 2).mono (by
      intro s hs; rw [Set.uIcc_of_le htbase] at hs; exact hs.1)).intervalIntegrable
  have hint4 : IntervalIntegrable (fun s => u' s ^ 2) MeasureTheory.volume (t - τ) t :=
    ((hcont.pow 2).mono (by
      intro s hs; rw [Set.uIcc_of_le (by linarith)] at hs; exact le_trans htbase hs.1)).intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, add_sub_cancel_left]
  rw [← intervalIntegral.integral_add_adjacent_intervals hint3 hint4, add_sub_cancel_left]
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hint2 (hint4.const_mul (t - τ))]
  congr 1; funext s; ring

lemma lk_int_part_nonneg {τ R tbase t : ℝ} {u' : ℝ → ℝ} (hR : 0 ≤ R)
    (hcont : ContinuousOn u' (Set.Ici tbase)) (htbase : tbase ≤ t - τ) (hτ : 0 < τ) :
    0 ≤ R * (((∫ s in tbase..t, s * u' s ^ 2) - (∫ s in tbase..(t - τ), s * u' s ^ 2)) -
      (t - τ) * ((∫ s in tbase..t, u' s ^ 2) - (∫ s in tbase..(t - τ), u' s ^ 2))) := by
  rw [lk_int_part_eq hcont htbase hτ]
  apply mul_nonneg hR
  apply intervalIntegral.integral_nonneg (by linarith)
  intro s hs
  exact mul_nonneg (by linarith [hs.1]) (sq_nonneg _)

lemma integral_psi_ge_quad {d α γ Gb umin umax kpsi_lo x : ℝ}
    (_hd : 0 < d) (hα : 0 < α) (_hγ : 0 < γ) (hGb : 0 < Gb)
    (humin : umin ≤ 0) (humax : 0 ≤ umax)
    (hx1 : umin ≤ x) (hx2 : x ≤ umax)
    (hsec : ∀ s : ℝ, umin ≤ s → s ≤ umax → s ≠ 0 → kpsi_lo ≤ psiFn d α γ Gb s / s) :
    (kpsi_lo / 2) * x ^ 2 ≤ ∫ s in (0 : ℝ)..x, psiFn d α γ Gb s := by
  have hint_psi : ∀ a b : ℝ, IntervalIntegrable (psiFn d α γ Gb) MeasureTheory.volume a b :=
    fun a b => (psiFn_continuous hα hGb).intervalIntegrable a b
  have hint_lin : ∀ a b : ℝ, IntervalIntegrable (fun s : ℝ => kpsi_lo * s) MeasureTheory.volume a b :=
    fun a b => (continuous_const.mul continuous_id).intervalIntegrable a b
  have hlin_val : (∫ s in (0 : ℝ)..x, kpsi_lo * s) = (kpsi_lo / 2) * x ^ 2 := by
    rw [intervalIntegral.integral_const_mul, integral_id]
    ring
  rw [← hlin_val]
  rcases le_or_gt 0 x with hx_nn | hx_neg
  · apply intervalIntegral.integral_mono_on hx_nn (hint_lin 0 x) (hint_psi 0 x)
    intro s hs
    by_cases hs0 : s = 0
    · subst hs0; simp [psiFn, hLog]
    · have hsp : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
      have := hsec s (le_trans humin hs.1) (le_trans hs.2 hx2) hs0
      exact (le_div_iff₀ hsp).mp this
  · rw [intervalIntegral.integral_symm x 0, intervalIntegral.integral_symm x 0]
    apply neg_le_neg
    apply intervalIntegral.integral_mono_on (le_of_lt hx_neg) (hint_psi x 0) (hint_lin x 0)
    intro s hs
    by_cases hs0 : s = 0
    · subst hs0; simp [psiFn, hLog]
    · have hsn : s < 0 := lt_of_le_of_ne hs.2 hs0
      have := hsec s (le_trans hx1 hs.1) (le_trans hs.2 humax) hs0
      have hmul := mul_le_mul_of_nonpos_right this (le_of_lt hsn)
      rw [div_mul_cancel₀ _ hs0] at hmul
      exact hmul

lemma lkVal_coercive {a d α γ τ Gb q R tbase umin umax kpsi_lo t : ℝ} {u v u' : ℝ → ℝ}
    (ha : 0 < a) (hd : 0 < d) (hα : 0 < α) (hγ : 0 < γ) (hGb : 0 < Gb) (hτ : 0 < τ)
    (hR : 0 ≤ R) (hkpsi : 0 < kpsi_lo) (hcoerc : q ^ 2 < a * kpsi_lo)
    (humin : umin ≤ 0) (humax : 0 ≤ umax)
    (hcont : ContinuousOn u' (Set.Ici tbase)) (htbase : tbase ≤ t - τ)
    (hu1 : umin ≤ u t) (hu2 : u t ≤ umax)
    (hsec : ∀ s : ℝ, umin ≤ s → s ≤ umax → s ≠ 0 → kpsi_lo ≤ psiFn d α γ Gb s / s) :
    let μ := (a * kpsi_lo - q ^ 2) / (2 * (a + kpsi_lo))
    0 < μ ∧ μ * (u t ^ 2 + v t ^ 2) ≤ lkVal a d α γ τ Gb q R tbase u v u' t := by
  intro μ
  have hμ_pos : 0 < μ := div_pos (by linarith) (by linarith)
  refine ⟨hμ_pos, ?_⟩
  have h1 := integral_psi_ge_quad hd hα hγ hGb humin humax hu1 hu2 hsec
  have h2 := lk_int_part_nonneg (R := R) hR hcont htbase hτ
  have hquad : μ * (u t ^ 2 + v t ^ 2) ≤ (kpsi_lo / 2) * u t ^ 2 - q * u t * v t + (a / 2) * v t ^ 2 := by
    set A_q := kpsi_lo / 2 - μ
    have hA : 0 < A_q := by
      simp only [A_q, μ]
      rw [sub_pos, div_lt_iff₀ (by linarith)]
      nlinarith
    have hdet : 0 ≤ A_q * (a / 2 - μ) - (q / 2) ^ 2 := by
      simp only [A_q, μ]
      have hden : (2 * (a + kpsi_lo)) ≠ 0 := by linarith
      have hnum : (kpsi_lo / 2 - (a * kpsi_lo - q ^ 2) / (2 * (a + kpsi_lo))) *
          (a / 2 - (a * kpsi_lo - q ^ 2) / (2 * (a + kpsi_lo))) - (q / 2) ^ 2 =
          ((a * kpsi_lo - q ^ 2) ^ 2) / (4 * (a + kpsi_lo) ^ 2) := by
        field_simp [hden]; ring
      rw [hnum]
      positivity
    have hsq : 0 ≤ A_q * (u t - (q / (2 * A_q)) * v t) ^ 2 +
        ((a / 2 - μ) - (q / 2) ^ 2 / A_q) * v t ^ 2 := by
      have hrem : 0 ≤ (a / 2 - μ) - (q / 2) ^ 2 / A_q := by
        rw [sub_nonneg, div_le_iff₀ hA]; linarith
      exact add_nonneg (mul_nonneg (le_of_lt hA) (sq_nonneg _)) (mul_nonneg hrem (sq_nonneg _))
    have hid : A_q * (u t - (q / (2 * A_q)) * v t) ^ 2 +
        ((a / 2 - μ) - (q / 2) ^ 2 / A_q) * v t ^ 2 =
        (kpsi_lo / 2) * u t ^ 2 - q * u t * v t + (a / 2) * v t ^ 2 - μ * (u t ^ 2 + v t ^ 2) := by
      have h1' : A_q * (u t - (q / (2 * A_q)) * v t) ^ 2 +
          ((a / 2 - μ) - (q / 2) ^ 2 / A_q) * v t ^ 2 =
          A_q * u t ^ 2 - q * u t * v t + (a / 2 - μ) * v t ^ 2 := by
        field_simp [ne_of_gt hA]; ring
      rw [h1']; simp only [A_q]; ring
    linarith
  unfold lkVal
  linarith

lemma cauchy_schwarz_u_diff {τ t : ℝ} (hτ : 0 < τ) {u u' : ℝ → ℝ}
    (hcont : ContinuousOn u' (Set.Icc (t - τ) t))
    (hderiv : ∀ s ∈ Set.Icc (t - τ) t, HasDerivAt u (u' s) s) :
    (u t - u (t - τ)) ^ 2 ≤ τ * ∫ s in (t - τ)..t, u' s ^ 2 := by
  have hint_u' : IntervalIntegrable u' MeasureTheory.volume (t - τ) t :=
    (hcont.mono (by rw [Set.uIcc_of_le (by linarith)])).intervalIntegrable
  have hint_u'2 : IntervalIntegrable (fun s => u' s ^ 2) MeasureTheory.volume (t - τ) t :=
    ((hcont.pow 2).mono (by rw [Set.uIcc_of_le (by linarith)])).intervalIntegrable
  have hftc : (∫ s in (t - τ)..t, u' s) = u t - u (t - τ) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs => hderiv s (by rwa [Set.uIcc_of_le (by linarith)] at hs)) hint_u'
  set w := (u t - u (t - τ)) / τ
  have hnn : 0 ≤ ∫ s in (t - τ)..t, (u' s - w) ^ 2 :=
    intervalIntegral.integral_nonneg (by linarith) (fun s _ => sq_nonneg _)
  have hexp : (∫ s in (t - τ)..t, (u' s - w) ^ 2) =
      (∫ s in (t - τ)..t, u' s ^ 2) - 2 * w * (∫ s in (t - τ)..t, u' s) + τ * w ^ 2 := by
    have hfun : (fun s => (u' s - w) ^ 2) = fun s => (u' s ^ 2 - (2 * w) * u' s) + w ^ 2 := by
      funext s; ring
    rw [hfun]
    have h1 := intervalIntegral.integral_add
      (f := fun s => u' s ^ 2 - (2 * w) * u' s) (g := fun _ => w ^ 2)
      (hint_u'2.sub (hint_u'.const_mul (2 * w))) intervalIntegrable_const
    rw [h1, intervalIntegral.integral_sub hint_u'2 (hint_u'.const_mul (2 * w)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    ring
  rw [hexp, hftc] at hnn
  have hw_eq : -2 * w * (u t - u (t - τ)) + τ * w ^ 2 = -((u t - u (t - τ)) ^ 2 / τ) := by
    simp only [w]; field_simp [ne_of_gt hτ]; ring
  have hle : (u t - u (t - τ)) ^ 2 / τ ≤ ∫ s in (t - τ)..t, u' s ^ 2 := by linarith [hnn, hw_eq]
  exact (div_le_iff₀ hτ).mp hle |>.trans (le_of_eq (mul_comm _ _))

/-- Control every sampled difference by the energy on the entire window,
including the degenerate subinterval when the delay vanishes. -/
lemma cauchy_window {τ t r : ℝ} (hτ : 0 < τ) (hr : r ∈ Set.Icc (t - τ) t)
    {u u' : ℝ → ℝ} (hcont : ContinuousOn u' (Set.Icc (t - τ) t))
    (hderiv : ∀ s ∈ Set.Icc (t - τ) t, HasDerivAt u (u' s) s) :
    (u t - u r) ^ 2 ≤ τ * ∫ s in (t - τ)..t, u' s ^ 2 := by
  have nn : 0 ≤ ∫ s in (t - τ)..t, u' s ^ 2 :=
    intervalIntegral.integral_nonneg (by linarith) (fun s _ => sq_nonneg _)
  rcases hr.2.eq_or_lt with e | e
  · rw [e, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    exact mul_nonneg hτ.le nn
  have sub : Set.Icc (t - (t - r)) t ⊆ Set.Icc (t - τ) t := by
    rw [sub_sub_cancel]
    exact Set.Icc_subset_Icc hr.1 le_rfl
  have z := cauchy_schwarz_u_diff (t := t) (sub_pos.mpr e)
    (hcont.mono sub) (fun s hs => hderiv s (sub hs))
  rw [sub_sub_cancel] at z
  have hl : IntervalIntegrable (fun s => u' s ^ 2) MeasureTheory.volume (t - τ) r :=
    ((hcont.pow 2).mono (by rw [Set.uIcc_of_le hr.1]
                            exact Set.Icc_subset_Icc le_rfl hr.2)).intervalIntegrable
  have hh : IntervalIntegrable (fun s => u' s ^ 2) MeasureTheory.volume r t :=
    ((hcont.pow 2).mono (by rw [Set.uIcc_of_le hr.2]
                            exact Set.Icc_subset_Icc hr.1 le_rfl)).intervalIntegrable
  have nnL : 0 ≤ ∫ s in (t - τ)..r, u' s ^ 2 :=
    intervalIntegral.integral_nonneg hr.1 (fun s _ => sq_nonneg _)
  have en : (∫ s in r..t, u' s ^ 2) ≤ ∫ s in (t - τ)..t, u' s ^ 2 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hl hh]
    exact le_add_of_nonneg_left nnL
  exact z.trans ((mul_le_mul_of_nonneg_left en (sub_nonneg.mpr hr.2)).trans
    (mul_le_mul_of_nonneg_right (by linarith [hr.1]) nn))

lemma lkVal_hasDerivAt {a b c d α γ τ Gb q R tbase t r : ℝ} {u v u' : ℝ → ℝ}
    (hα : 0 < α) (hGb : 0 < Gb) (htbase : tbase < t - τ) (hτ : 0 < τ)
    (hcont_u' : ContinuousOn u' (Set.Ici tbase))
    (hu_d : HasDerivAt u (u' t) t)
    (hu'_eq : u' t = -phiFn b Gb (u t) - a * v t)
    (hv_d : HasDerivAt v (psiFn d α γ Gb (u r) - c * v t) t) :
    HasDerivAt (lkVal a d α γ τ Gb q R tbase u v u')
      (-psiFn d α γ Gb (u t) * phiFn b Gb (u t) - q * u t * psiFn d α γ Gb (u t)
        + q * (phiFn b Gb (u t) + c * u t) * v t - a * (c - q) * v t ^ 2
        + (q * u t - a * v t) * (psiFn d α γ Gb (u t) - psiFn d α γ Gb (u r))
        + R * τ * (phiFn b Gb (u t) + a * v t) ^ 2
        - R * ∫ s in (t - τ)..t, u' s ^ 2) t := by
  have ht_gt : tbase < t := by linarith
  -- Term 1: `∫_0^{u(t)} psi(s) ds`
  have h1 : HasDerivAt (fun x => ∫ s in (0 : ℝ)..(u x), psiFn d α γ Gb s)
      (psiFn d α γ Gb (u t) * u' t) t := by
    have hint_d : HasDerivAt (fun y => ∫ s in (0 : ℝ)..y, psiFn d α γ Gb s)
        (psiFn d α γ Gb (u t)) (u t) :=
      intervalIntegral.integral_hasDerivAt_right
        ((psiFn_continuous hα hGb).intervalIntegrable 0 (u t))
        ((psiFn_continuous hα hGb).stronglyMeasurableAtFilter _ _)
        (psiFn_continuous hα hGb).continuousAt
    exact hint_d.comp t hu_d
  -- Term 2: `- q * u t * v t`
  have h2 : HasDerivAt (fun x => q * u x * v x)
      (q * u' t * v t + q * u t * (psiFn d α γ Gb (u r) - c * v t)) t := by
    have := (hu_d.const_mul q).fun_mul hv_d
    exact this.congr_deriv (by ring)
  -- Term 3: `(a / 2) * v t ^ 2`
  have h3 : HasDerivAt (fun x => (a / 2) * v x ^ 2)
      (a * v t * (psiFn d α γ Gb (u r) - c * v t)) t := by
    have hsq : HasDerivAt (fun x => v x ^ 2)
        (2 * v t * (psiFn d α γ Gb (u r) - c * v t)) t := by
      have := (hasDerivAt_pow 2 (v t)).comp t hv_d
      exact this.congr_deriv (by ring)
    exact (hsq.const_mul (a / 2)).congr_deriv (by ring)
  -- Term 4: `R * ((F1 t - F1 (t - τ)) - (t - τ) * (F0 t - F0 (t - τ)))`
  have hcont_f1 : ContinuousOn (fun s => s * u' s ^ 2) (Set.Ici tbase) :=
    continuousOn_id.mul (hcont_u'.pow 2)
  have hcont_f0 : ContinuousOn (fun s => u' s ^ 2) (Set.Ici tbase) := hcont_u'.pow 2
  have hF1_t : HasDerivAt (fun x => ∫ s in tbase..x, s * u' s ^ 2) (t * u' t ^ 2) t :=
    integral_hasDerivAt_of_continuousOn_Ici hcont_f1 ht_gt
  have hF1_tau : HasDerivAt (fun x => ∫ s in tbase..(x - τ), s * u' s ^ 2)
      ((t - τ) * u' (t - τ) ^ 2) t := by
    have hd := integral_hasDerivAt_of_continuousOn_Ici hcont_f1 htbase
    have hshift : HasDerivAt (fun x : ℝ => x - τ) 1 t :=
      ((hasDerivAt_id t).sub_const τ)
    change HasDerivAt ((fun y => ∫ s in tbase..y, s * u' s ^ 2) ∘ fun x => x - τ)
      ((t - τ) * u' (t - τ) ^ 2) t
    simpa only [mul_one] using hd.comp t hshift
  have hF0_t : HasDerivAt (fun x => ∫ s in tbase..x, u' s ^ 2) (u' t ^ 2) t :=
    integral_hasDerivAt_of_continuousOn_Ici hcont_f0 ht_gt
  have hF0_tau : HasDerivAt (fun x => ∫ s in tbase..(x - τ), u' s ^ 2) (u' (t - τ) ^ 2) t := by
    have hd := integral_hasDerivAt_of_continuousOn_Ici hcont_f0 htbase
    have hshift : HasDerivAt (fun x : ℝ => x - τ) 1 t :=
      ((hasDerivAt_id t).sub_const τ)
    change HasDerivAt ((fun y => ∫ s in tbase..y, u' s ^ 2) ∘ fun x => x - τ)
      (u' (t - τ) ^ 2) t
    simpa only [mul_one] using hd.comp t hshift
  have hshift_id : HasDerivAt (fun x : ℝ => x - τ) 1 t :=
    ((hasDerivAt_id t).fun_sub (hasDerivAt_const t τ)).congr_deriv (by ring)
  have hprod : HasDerivAt
      (fun x => (x - τ) * ((∫ s in tbase..x, u' s ^ 2) - (∫ s in tbase..(x - τ), u' s ^ 2)))
      (1 * ((∫ s in tbase..t, u' s ^ 2) - (∫ s in tbase..(t - τ), u' s ^ 2)) +
        (t - τ) * (u' t ^ 2 - u' (t - τ) ^ 2)) t :=
    hshift_id.fun_mul (hF0_t.fun_sub hF0_tau)
  have h4 := ((hF1_t.fun_sub hF1_tau).fun_sub hprod).const_mul R
  have hint_sub : (∫ s in tbase..t, u' s ^ 2) - (∫ s in tbase..(t - τ), u' s ^ 2) =
      ∫ s in (t - τ)..t, u' s ^ 2 := by
    have hintA : IntervalIntegrable (fun s => u' s ^ 2) MeasureTheory.volume tbase (t - τ) :=
      ((hcont_f0.mono (by intro s hs; rw [Set.uIcc_of_le (le_of_lt htbase)] at hs; exact hs.1))).intervalIntegrable
    have hintB : IntervalIntegrable (fun s => u' s ^ 2) MeasureTheory.volume (t - τ) t :=
      ((hcont_f0.mono (by intro s hs; rw [Set.uIcc_of_le (by linarith)] at hs; exact le_trans (le_of_lt htbase) hs.1))).intervalIntegrable
    rw [← intervalIntegral.integral_add_adjacent_intervals hintA hintB, add_sub_cancel_left]
  have hall := ((h1.fun_sub h2).fun_add h3).fun_add h4
  refine hall.congr_deriv ?_
  rw [hint_sub, hu'_eq]
  ring

lemma quad_dissipation_bound {a c q S C kpsi_lo kphi_lo kphi_hi η kphi kpsi U V : ℝ}
    (hS : 0 < S) (hD_pos : 0 < a * (c - q) - S * a ^ 2 - C * a ^ 2 - η)
    (hkphi_nn : 0 ≤ kphi_lo)
    (hkp_lo : kphi_lo ≤ kphi) (hkp_hi : kphi ≤ kphi_hi)
    (hkpsi : kpsi_lo ≤ kpsi) (hq_nn : 0 ≤ q)
    (hA_lo : 0 < kpsi_lo * (kphi_lo + q) - S * kphi_lo ^ 2 - C * q ^ 2 - η)
    (hA_hi : 0 < kpsi_lo * (kphi_hi + q) - S * kphi_hi ^ 2 - C * q ^ 2 - η)
    (hdet_lo : 0 < (kpsi_lo * (kphi_lo + q) - S * kphi_lo ^ 2 - C * q ^ 2 - η) *
        (a * (c - q) - S * a ^ 2 - C * a ^ 2 - η) -
        (-(1 / 2 : ℝ) * q * (kphi_lo + c) - S * a * kphi_lo + C * q * a) ^ 2)
    (hdet_hi : 0 < (kpsi_lo * (kphi_hi + q) - S * kphi_hi ^ 2 - C * q ^ 2 - η) *
        (a * (c - q) - S * a ^ 2 - C * a ^ 2 - η) -
        (-(1 / 2 : ℝ) * q * (kphi_hi + c) - S * a * kphi_hi + C * q * a) ^ 2) :
    η * (U ^ 2 + V ^ 2) ≤
      (kpsi * (kphi + q) - S * kphi ^ 2 - C * q ^ 2) * U ^ 2
        + 2 * (-(1 / 2 : ℝ) * q * (kphi + c) - S * a * kphi + C * q * a) * U * V
        + (a * (c - q) - S * a ^ 2 - C * a ^ 2) * V ^ 2 := by
  set D' := a * (c - q) - S * a ^ 2 - C * a ^ 2 - η
  set A0 := kpsi_lo * (kphi + q) - S * kphi ^ 2 - C * q ^ 2 - η
  set A' := kpsi * (kphi + q) - S * kphi ^ 2 - C * q ^ 2 - η
  set B := -(1 / 2 : ℝ) * q * (kphi + c) - S * a * kphi + C * q * a
  -- Step 1: Concavity in `kphi` gives `0 < A0` and `0 < A0 * D' - B^2`.
  have hspan : 0 ≤ kphi_hi - kphi_lo := by linarith
  have hA0_pos : 0 < A0 := by
    by_cases heq : kphi_lo = kphi_hi
    · have hk : kphi = kphi_lo := by linarith
      simpa [A0, hk] using hA_lo
    · have hsp : 0 < kphi_hi - kphi_lo := lt_of_le_of_ne hspan (by intro h; exact heq (by linarith))
      set t := (kphi - kphi_lo) / (kphi_hi - kphi_lo)
      have ht0 : 0 ≤ t := div_nonneg (by linarith) (le_of_lt hsp)
      have ht1 : t ≤ 1 := (div_le_one hsp).mpr (by linarith)
      have hid : A0 = (1 - t) * (kpsi_lo * (kphi_lo + q) - S * kphi_lo ^ 2 - C * q ^ 2 - η) +
          t * (kpsi_lo * (kphi_hi + q) - S * kphi_hi ^ 2 - C * q ^ 2 - η) +
          S * (kphi - kphi_lo) * (kphi_hi - kphi) := by
        simp only [A0, t]; field_simp [ne_of_gt hsp]; ring
      rw [hid]
      have h1 : 0 ≤ (1 - t) * (kpsi_lo * (kphi_lo + q) - S * kphi_lo ^ 2 - C * q ^ 2 - η) :=
        mul_nonneg (by linarith) (le_of_lt hA_lo)
      have h2 : 0 ≤ t * (kpsi_lo * (kphi_hi + q) - S * kphi_hi ^ 2 - C * q ^ 2 - η) :=
        mul_nonneg ht0 (le_of_lt hA_hi)
      have h3 : 0 ≤ S * (kphi - kphi_lo) * (kphi_hi - kphi) :=
        mul_nonneg (mul_nonneg (le_of_lt hS) (by linarith)) (by linarith)
      -- At least one of `1 - t` or `t` is positive!
      have hpos12 : 0 < (1 - t) * (kpsi_lo * (kphi_lo + q) - S * kphi_lo ^ 2 - C * q ^ 2 - η) +
          t * (kpsi_lo * (kphi_hi + q) - S * kphi_hi ^ 2 - C * q ^ 2 - η) := by
        rcases eq_or_lt_of_le ht0 with ht0' | htp
        · rw [← ht0']; simp [hA_lo]
        · linarith [mul_pos htp hA_hi]
      linarith
  have hdet0_pos : 0 < A0 * D' - B ^ 2 := by
    by_cases heq : kphi_lo = kphi_hi
    · have hk : kphi = kphi_lo := by linarith
      simpa [A0, D', B, hk] using hdet_lo
    · have hsp : 0 < kphi_hi - kphi_lo := lt_of_le_of_ne hspan (by intro h; exact heq (by linarith))
      set t := (kphi - kphi_lo) / (kphi_hi - kphi_lo)
      have ht0 : 0 ≤ t := div_nonneg (by linarith) (le_of_lt hsp)
      have ht1 : t ≤ 1 := (div_le_one hsp).mpr (by linarith)
      set P_lo := (kpsi_lo * (kphi_lo + q) - S * kphi_lo ^ 2 - C * q ^ 2 - η) * D' -
          (-(1 / 2 : ℝ) * q * (kphi_lo + c) - S * a * kphi_lo + C * q * a) ^ 2
      set P_hi := (kpsi_lo * (kphi_hi + q) - S * kphi_hi ^ 2 - C * q ^ 2 - η) * D' -
          (-(1 / 2 : ℝ) * q * (kphi_hi + c) - S * a * kphi_hi + C * q * a) ^ 2
      have hid : A0 * D' - B ^ 2 = (1 - t) * P_lo + t * P_hi +
          (S * D' + (q / 2 + S * a) ^ 2) * (kphi - kphi_lo) * (kphi_hi - kphi) := by
        simp only [A0, B, P_lo, P_hi, t]
        field_simp [ne_of_gt hsp]
        ring
      rw [hid]
      have h3 : 0 ≤ (S * D' + (q / 2 + S * a) ^ 2) * (kphi - kphi_lo) * (kphi_hi - kphi) := by
        have hc2 : 0 ≤ S * D' + (q / 2 + S * a) ^ 2 := add_nonneg (mul_nonneg (le_of_lt hS) (le_of_lt hD_pos)) (sq_nonneg _)
        exact mul_nonneg (mul_nonneg hc2 (by linarith)) (by linarith)
      have hpos12 : 0 < (1 - t) * P_lo + t * P_hi := by
        rcases eq_or_lt_of_le ht0 with ht0' | htp
        · rw [← ht0']; simpa only [sub_zero, one_mul, zero_mul, add_zero] using hdet_lo
        · have h1 : 0 ≤ (1 - t) * P_lo := mul_nonneg (by linarith) (le_of_lt hdet_lo)
          have h2 : 0 < t * P_hi := mul_pos htp hdet_hi
          linarith
      linarith
  have hform0 : 0 ≤ A0 * U ^ 2 + 2 * B * U * V + D' * V ^ 2 := by
    have hid : A0 * U ^ 2 + 2 * B * U * V + D' * V ^ 2 =
        A0 * (U + (B / A0) * V) ^ 2 + ((A0 * D' - B ^ 2) / A0) * V ^ 2 := by
      field_simp [ne_of_gt hA0_pos]; ring
    rw [hid]
    exact add_nonneg (mul_nonneg (le_of_lt hA0_pos) (sq_nonneg _))
      (mul_nonneg (div_nonneg (le_of_lt hdet0_pos) (le_of_lt hA0_pos)) (sq_nonneg _))
  have hkpq : 0 ≤ kphi + q := by linarith
  have hA'_ge : A0 ≤ A' := by
    simp only [A0, A']
    nlinarith only [hkpsi, hkpq]
  have hform : 0 ≤ A' * U ^ 2 + 2 * B * U * V + D' * V ^ 2 := by
    nlinarith only [hform0, hA'_ge, sq_nonneg U]
  have hring : A' * U ^ 2 + 2 * B * U * V + D' * V ^ 2 =
      ((kpsi * (kphi + q) - S * kphi ^ 2 - C * q ^ 2) * U ^ 2
        + 2 * (-(1 / 2 : ℝ) * q * (kphi + c) - S * a * kphi + C * q * a) * U * V
        + (a * (c - q) - S * a ^ 2 - C * a ^ 2) * V ^ 2) - η * (U ^ 2 + V ^ 2) := by
    simp only [A', B, D']; ring
  linarith only [hform, hring]

/-! ### Section 6: Barbalat's lemma, global attractivity, and Lyapunov stability -/

lemma barbalat_lipschitz {h : ℝ → ℝ} {T K M : ℝ} (hK : 0 < K)
    (hnn : ∀ t : ℝ, T ≤ t → 0 ≤ h t)
    (hlip : ∀ t1 t2 : ℝ, T ≤ t1 → T ≤ t2 → |h t1 - h t2| ≤ K * |t1 - t2|)
    (hint_le : ∀ t : ℝ, T ≤ t → (∫ s in T..t, h s) ≤ M) :
    Filter.Tendsto h Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_contra hnot
  push Not at hnot
  -- Construct an infinite sequence `t_n` with `t_{n+1} ≥ t_n + ε / (2 * K)` and `h (t_n) ≥ ε`.
  -- Each bump contributes at least `ε^2 / (4 * K)` to the integral, contradicting `≤ M`.
  have hstep : ∀ A : ℝ, T ≤ A → ∃ t : ℝ, A ≤ t ∧ ε ≤ h t := by
    intro A _
    obtain ⟨t, htA, hdist⟩ := hnot A
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnn t (by linarith))] at hdist
    exact ⟨t, htA, hdist⟩
  let δ := ε / (2 * K)
  have hδ : 0 < δ := div_pos hε (by linarith)
  have hbump : ∀ t : ℝ, T ≤ t → ε ≤ h t → ε ^ 2 / (4 * K) ≤ ∫ s in t..(t + δ), h s := by
    intro t ht hht
    have hcont : ContinuousOn h (Set.Icc t (t + δ)) := by
      intro s hs
      rw [Metric.continuousWithinAt_iff]
      intro r hr
      refine ⟨r / K, div_pos hr hK, fun y hy hdy => ?_⟩
      rw [Real.dist_eq] at hdy ⊢
      calc |h y - h s| ≤ K * |y - s| := hlip y s (le_trans ht hy.1) (le_trans ht hs.1)
        _ < K * (r / K) := mul_lt_mul_of_pos_left hdy hK
        _ = r := mul_div_cancel₀ _ (ne_of_gt hK)
    have hint_h : IntervalIntegrable h MeasureTheory.volume t (t + δ) :=
      (hcont.mono (by rw [Set.uIcc_of_le (by linarith)])).intervalIntegrable
    have hge : ∀ s ∈ Set.Icc t (t + δ), ε / 2 ≤ h s := by
      intro s hs
      have h1 := hlip s t (le_trans ht hs.1) ht
      have hst_abs : |s - t| = s - t := abs_of_nonneg (by linarith [hs.1])
      rw [hst_abs] at h1
      have h2 : K * (s - t) ≤ ε / 2 := by
        have : s - t ≤ δ := by linarith [hs.2]
        calc K * (s - t) ≤ K * δ := mul_le_mul_of_nonneg_left this (le_of_lt hK)
          _ = ε / 2 := by simp only [δ]; field_simp [ne_of_gt hK]
      have h3 := (abs_le.mp h1).1
      linarith
    have hmono := intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const hint_h hge
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hcalc : (t + δ - t) * (ε / 2) = ε ^ 2 / (4 * K) := by
      simp only [δ]; field_simp [ne_of_gt hK]; ring
    linarith
  -- Inductively prove `∀ n : ℕ, ∃ t ≥ T, (n : ℝ) * (ε ^ 2 / (4 * K)) ≤ ∫ s in T..t, h s`.
  have hcont_all : ContinuousOn h (Set.Ici T) := by
    intro s hs
    rw [Metric.continuousWithinAt_iff]
    intro r hr
    refine ⟨r / K, div_pos hr hK, fun y hy hdy => ?_⟩
    rw [Real.dist_eq] at hdy ⊢
    calc |h y - h s| ≤ K * |y - s| := hlip y s hy hs
      _ < K * (r / K) := mul_lt_mul_of_pos_left hdy hK
      _ = r := mul_div_cancel₀ _ (ne_of_gt hK)
  have hind : ∀ n : ℕ, ∃ t : ℝ, T ≤ t ∧ (n : ℝ) * (ε ^ 2 / (4 * K)) ≤ ∫ s in T..t, h s := by
    intro n
    induction n with
    | zero => exact ⟨T, le_rfl, by simp⟩
    | succ n ih =>
      obtain ⟨tn, htnT, htn_int⟩ := ih
      obtain ⟨t', ht'ge, hht'⟩ := hstep tn htnT
      have ht'T : T ≤ t' := le_trans htnT ht'ge
      have hint1 : IntervalIntegrable h MeasureTheory.volume T tn :=
        (hcont_all.mono (by intro s hs; rw [Set.uIcc_of_le htnT] at hs; exact hs.1)).intervalIntegrable
      have hint2 : IntervalIntegrable h MeasureTheory.volume tn t' :=
        (hcont_all.mono (by intro s hs; rw [Set.uIcc_of_le ht'ge] at hs; exact le_trans htnT hs.1)).intervalIntegrable
      have hint3 : IntervalIntegrable h MeasureTheory.volume t' (t' + δ) :=
        (hcont_all.mono (by intro s hs; rw [Set.uIcc_of_le (by linarith)] at hs; exact le_trans ht'T hs.1)).intervalIntegrable
      have hmid_nn : 0 ≤ ∫ s in tn..t', h s :=
        intervalIntegral.integral_nonneg ht'ge (fun s hs => hnn s (le_trans htnT hs.1))
      have hb := hbump t' ht'T hht'
      refine ⟨t' + δ, by linarith, ?_⟩
      have hsplit1 := intervalIntegral.integral_add_adjacent_intervals (hint1.trans hint2) hint3
      have hsplit2 := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
      push_cast
      linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (M / (ε ^ 2 / (4 * K)))
  obtain ⟨tN, htNT, hge⟩ := hind N
  have hle := hint_le tN htNT
  have hpos_step : 0 < ε ^ 2 / (4 * K) := by positivity
  have hMlt : M < (N : ℝ) * (ε ^ 2 / (4 * K)) := (div_lt_iff₀ hpos_step).mp hN
  linarith

/-! ### Section 7: Standalone stability helpers, dissipation, attractivity, and GAS theorem -/

lemma exp_sub_one_abs_le {s : ℝ} (hs : |s| ≤ 1) : |Real.exp s - 1| ≤ 3 * |s| := by
  have h1 := Real.exp_one_lt_d9
  rcases le_or_gt 0 s with hnn | hneg
  · rw [abs_of_nonneg hnn] at hs ⊢
    have hpos1 : 0 ≤ Real.exp s - 1 := by linarith [Real.one_le_exp hnn]
    rw [abs_of_nonneg hpos1]
    by_cases hs0 : s = 0
    · subst hs0; simp
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Real.exp Real.exp
        (lt_of_le_of_ne hnn (Ne.symm hs0)) Real.continuous_exp.continuousOn
        (fun x _ => Real.hasDerivAt_exp x)
      rw [Real.exp_zero, sub_zero] at hslope
      have heq : Real.exp s - 1 = Real.exp c * s := by
        rw [hslope, div_mul_cancel₀ _ hs0]
      have hc1 : Real.exp c ≤ 3 :=
        le_trans (Real.exp_le_exp.mpr (le_trans (le_of_lt hc.2) hs)) (by linarith)
      nlinarith
  · rw [abs_of_neg hneg] at hs ⊢
    have hneg1 : Real.exp s - 1 ≤ 0 := by linarith [Real.exp_le_one_iff.mpr (le_of_lt hneg)]
    rw [abs_of_nonpos hneg1]
    have h1' := Real.add_one_le_exp s
    linarith

lemma abs_log_div_le {Gb x : ℝ} (hGb : 0 < Gb) (hx : Gb / 2 ≤ x) :
    |Real.log (x / Gb)| ≤ (2 / Gb) * |x - Gb| := by
  have hxp : 0 < x := by linarith
  rcases le_or_gt Gb x with hge | hlt
  · rw [abs_of_nonneg (Real.log_nonneg ((one_le_div hGb).mpr hge)),
      abs_of_nonneg (by linarith)]
    have h2 : Real.log (x / Gb) ≤ x / Gb - 1 := Real.log_le_sub_one_of_pos (div_pos hxp hGb)
    have h3 : x / Gb - 1 = (x - Gb) / Gb := by field_simp [ne_of_gt hGb]
    rw [h3] at h2
    have h4 : (x - Gb) / Gb ≤ (2 / Gb) * (x - Gb) := by
      have hnn : 0 ≤ (x - Gb) / Gb := div_nonneg (by linarith) (le_of_lt hGb)
      have heq : (2 / Gb) * (x - Gb) = 2 * ((x - Gb) / Gb) := by ring
      linarith
    linarith
  · rw [abs_of_neg (Real.log_neg (div_pos hxp hGb) ((div_lt_one hGb).mpr hlt)),
      abs_of_neg (by linarith), ← Real.log_inv, inv_div]
    have h2 : Real.log (Gb / x) ≤ Gb / x - 1 := Real.log_le_sub_one_of_pos (div_pos hGb hxp)
    have h3 : Gb / x - 1 = (Gb - x) / x := by field_simp [ne_of_gt hxp]
    rw [h3] at h2
    have h4 : (Gb - x) / x ≤ (Gb - x) / (Gb / 2) :=
      div_le_div_of_nonneg_left (by linarith) (by linarith) hx
    have h5 : (Gb - x) / (Gb / 2) = (2 / Gb) * (Gb - x) := by field_simp [ne_of_gt hGb]
    linarith

lemma hill_lipschitz_at_eq {d α γ Gb x : ℝ} (hd : 0 < d) (hα : 0 < α) (hγ : 0 < γ)
    (hGb : 0 < Gb) (hx : Gb / 2 ≤ x) :
    |hill α γ x - hill α γ Gb| ≤ (γ / (2 * Gb)) * |x - Gb| := by
  have hxp : 0 < x := by linarith
  have h1 := psiFn_lipschitz hd hα hγ hGb (Real.log (x / Gb)) 0
  have hpsi_x : psiFn d α γ Gb (Real.log (x / Gb)) = d * (hill α γ x - hill α γ Gb) := by
    simp only [psiFn, hLog, Real.exp_log (div_pos hxp hGb), mul_div_cancel₀ _ (ne_of_gt hGb)]
  have hpsi_0 : psiFn d α γ Gb 0 = 0 := by simp [psiFn, hLog]
  rw [hpsi_x, hpsi_0, sub_zero, sub_zero, abs_mul, abs_of_pos hd] at h1
  have hlog_le := abs_log_div_le hGb hx
  have h2 : d * |hill α γ x - hill α γ Gb| ≤ d * ((γ / (2 * Gb)) * |x - Gb|) := by
    calc d * |hill α γ x - hill α γ Gb| ≤ (d * γ / 4) * |Real.log (x / Gb)| := h1
      _ ≤ (d * γ / 4) * ((2 / Gb) * |x - Gb|) :=
          mul_le_mul_of_nonneg_left hlog_le (by positivity)
      _ = d * ((γ / (2 * Gb)) * |x - Gb|) := by ring
  exact le_of_mul_le_mul_left h2 hd

lemma lk_dissipation_of_box
    {a b c d e α γ τ Gb Ib Gmin Gmax kphi_lo kphi_hi kpsi_lo q S η tbase t : ℝ}
    {G I : ℝ → ℝ}
    (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hα : 0 < α) (hγ : 0 < γ) (hτ : 0 < τ)
    (hEq : IsPositiveEquilibrium a b c d e α γ (Gb, Ib))
    (hGmin_pos : 0 < Gmin)
    (hkphi_lo_pos : 0 < kphi_lo) (hq_pos : 0 < q) (hS_pos : 0 < S)
    (hphi_sec : ∀ s : ℝ, Real.log (Gmin / Gb) ≤ s → s ≤ Real.log (Gmax / Gb) → s ≠ 0 →
      kphi_lo ≤ phiFn b Gb s / s ∧ phiFn b Gb s / s ≤ kphi_hi)
    (hpsi_sec : ∀ s : ℝ, Real.log (Gmin / Gb) ≤ s → s ≤ Real.log (Gmax / Gb) → s ≠ 0 →
      kpsi_lo ≤ psiFn d α γ Gb s / s)
    (hD_pos : 0 < a * (c - q) - S * a ^ 2 - ((d * γ / 4) ^ 2 * τ ^ 2 / (4 * S)) * a ^ 2 - η)
    (hA_lo : 0 < kpsi_lo * (kphi_lo + q) - S * kphi_lo ^ 2 -
      ((d * γ / 4) ^ 2 * τ ^ 2 / (4 * S)) * q ^ 2 - η)
    (hA_hi : 0 < kpsi_lo * (kphi_hi + q) - S * kphi_hi ^ 2 -
      ((d * γ / 4) ^ 2 * τ ^ 2 / (4 * S)) * q ^ 2 - η)
    (hdet_lo : 0 < (kpsi_lo * (kphi_lo + q) - S * kphi_lo ^ 2 -
        ((d * γ / 4) ^ 2 * τ ^ 2 / (4 * S)) * q ^ 2 - η) *
        (a * (c - q) - S * a ^ 2 - ((d * γ / 4) ^ 2 * τ ^ 2 / (4 * S)) * a ^ 2 - η) -
        (-(1 / 2 : ℝ) * q * (kphi_lo + c) - S * a * kphi_lo +
          ((d * γ / 4) ^ 2 * τ ^ 2 / (4 * S)) * q * a) ^ 2)
    (hdet_hi : 0 < (kpsi_lo * (kphi_hi + q) - S * kphi_hi ^ 2 -
        ((d * γ / 4) ^ 2 * τ ^ 2 / (4 * S)) * q ^ 2 - η) *
        (a * (c - q) - S * a ^ 2 - ((d * γ / 4) ^ 2 * τ ^ 2 / (4 * S)) * a ^ 2 - η) -
        (-(1 / 2 : ℝ) * q * (kphi_hi + c) - S * a * kphi_hi +
          ((d * γ / 4) ^ 2 * τ ^ 2 / (4 * S)) * q * a) ^ 2)
    (hsol : WindowSolution a b c d e α γ τ G I)
    (htbase_pos : 0 < tbase) (ht_gt : tbase + τ < t)
    (hG1 : Gmin ≤ G t) (hG2 : G t ≤ Gmax) :
    let u := fun s => Real.log (G s / Gb)
    let v := fun s => I s - Ib
    let u' := fun s => -phiFn b Gb (u s) - a * v s
    ∃ V' : ℝ, HasDerivAt (lkVal a d α γ τ Gb q (S / τ) tbase u v u') V' t ∧
      V' ≤ -η * (u t ^ 2 + v t ^ 2) := by
  intro u v u'
  have hGb_pos : 0 < Gb := hEq.1
  set L := d * γ / 4
  have hL_pos : 0 < L := by positivity
  set R := S / τ
  set C := L ^ 2 * τ ^ 2 / (4 * S)
  have hpos := solutions_positive hb hc hd hα hγ hτ hsol
  have hu_deriv : ∀ s : ℝ, 0 < s → HasDerivAt u (u' s) s := by
    intro s hs
    have hGs : 0 < G s := (hpos s (le_of_lt hs)).1
    have hdG := hsol.2.2.2.1 s hs
    have hd_div : HasDerivAt (fun x => G x / Gb) ((b - e * G s - a * G s * I s) / Gb) s :=
      hdG.div_const Gb
    have hd_log := hd_div.log (ne_of_gt (div_pos hGs hGb_pos))
    refine hd_log.congr_deriv ?_
    have hexp : Real.exp (-u s) = Gb / G s := by
      simp only [u, Real.exp_neg, Real.exp_log (div_pos hGs hGb_pos), inv_div]
    simp only [u', phiFn, v, hexp]
    have hEq1 : b = e * Gb + a * Gb * Ib := by linarith [hEq.2.2.1]
    rw [hEq1]
    field_simp [ne_of_gt hGs, ne_of_gt hGb_pos]
    ring
  have hv_deriv : ∀ s : ℝ, τ < s → HasDerivAt v (psiFn d α γ Gb (u (obs hsol s)) - c * v s) s := by
    intro s hs
    have hs0 : 0 < s := lt_trans hτ hs
    have hdI := (obs_spec hsol (s := s) hs0).2
    have hd := hdI.sub_const Ib
    refine hd.congr_deriv ?_
    have hGtau : 0 < G (obs hsol s) := (hpos (obs hsol s) (by linarith [(obs_spec hsol hs0).1.1])).1
    have hexp : Gb * Real.exp (u (obs hsol s)) = G (obs hsol s) := by
      simp only [u, Real.exp_log (div_pos hGtau hGb_pos)]
      exact mul_div_cancel₀ _ (ne_of_gt hGb_pos)
    simp only [psiFn, hLog, v, hexp]
    linarith [hEq.2.2.2]
  have hcont_u : ContinuousOn u (Set.Ici tbase) := by
    have hG_cont : ContinuousOn (fun s => G s / Gb) (Set.Ici tbase) :=
      (hsol.1.mono (fun s hs => by have : tbase ≤ s := hs; show -τ ≤ s; linarith)).div_const Gb
    exact hG_cont.log (fun s hs => ne_of_gt (div_pos (hpos s (by have : tbase ≤ s := hs; linarith)).1 hGb_pos))
  have hcont_v : ContinuousOn v (Set.Ici tbase) :=
    (hsol.2.1.mono (fun s hs => by have : tbase ≤ s := hs; show -τ ≤ s; linarith)).sub continuousOn_const
  have hcont_u' : ContinuousOn u' (Set.Ici tbase) := by
    unfold u' phiFn
    exact (continuousOn_const.mul
      (continuousOn_const.sub (Real.continuous_exp.comp_continuousOn hcont_u.neg))).neg.sub
      (continuousOn_const.mul hcont_v)
  have hVd := lkVal_hasDerivAt (a := a) (b := b) (c := c) (d := d) (α := α) (γ := γ)
    (τ := τ) (Gb := Gb) (q := q) (R := R) (tbase := tbase) (t := t)
    hα hGb_pos (by linarith) hτ hcont_u'
    (hu_deriv t (by linarith)) rfl (hv_deriv t (by linarith))
  refine ⟨_, hVd, ?_⟩
  have hcs := cauchy_window (t := t) hτ (obs_spec hsol (s := t) (by linarith)).1
    (hcont_u'.mono (fun s hs => by show tbase ≤ s; linarith [hs.1]))
    (fun s hs => hu_deriv s (by linarith [hs.1]))
  have hlip := psiFn_lipschitz hd hα hγ hGb_pos (u t) (u (obs hsol t))
  set dpsi := psiFn d α γ Gb (u t) - psiFn d α γ Gb (u (obs hsol t))
  have hdpsi_sq : dpsi ^ 2 ≤ L ^ 2 * τ * ∫ s in (t - τ)..t, u' s ^ 2 := by
    have h1 : dpsi ^ 2 ≤ (L * |u t - u (obs hsol t)|) ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_nonneg (mul_nonneg (le_of_lt hL_pos) (abs_nonneg _))]; exact hlip)
    have h2 : (L * |u t - u (obs hsol t)|) ^ 2 = L ^ 2 * (u t - u (obs hsol t)) ^ 2 := by
      rw [mul_pow, sq_abs]
    rw [h2] at h1
    calc dpsi ^ 2 ≤ L ^ 2 * (u t - u (obs hsol t)) ^ 2 := h1
      _ ≤ L ^ 2 * (τ * ∫ s in (t - τ)..t, u' s ^ 2) := mul_le_mul_of_nonneg_left hcs (sq_nonneg L)
      _ = L ^ 2 * τ * ∫ s in (t - τ)..t, u' s ^ 2 := by ring
  have hamgm : (q * u t - a * v t) * dpsi ≤
      C * (q * u t - a * v t) ^ 2 + R * ∫ s in (t - τ)..t, u' s ^ 2 := by
    have hC_pos : 0 < C := by positivity
    have hsq : 0 ≤ (Real.sqrt C * (q * u t - a * v t) - dpsi / (2 * Real.sqrt C)) ^ 2 := sq_nonneg _
    have h1 : (q * u t - a * v t) * dpsi ≤ C * (q * u t - a * v t) ^ 2 + dpsi ^ 2 / (4 * C) := by
      have hsqrt_ne : Real.sqrt C ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hC_pos)
      have hsq_eq : (Real.sqrt C * (q * u t - a * v t) - dpsi / (2 * Real.sqrt C)) ^ 2 =
          C * (q * u t - a * v t) ^ 2 - (q * u t - a * v t) * dpsi + dpsi ^ 2 / (4 * C) := by
        field_simp [hsqrt_ne]
        rw [Real.sq_sqrt (le_of_lt hC_pos)]
        ring
      linarith only [hsq, hsq_eq]
    have h2 : dpsi ^ 2 / (4 * C) ≤ R * ∫ s in (t - τ)..t, u' s ^ 2 := by
      have hdiv := div_le_div_of_nonneg_right hdpsi_sq (by positivity : 0 ≤ 4 * C)
      have hcoef : L ^ 2 * τ * (∫ s in (t - τ)..t, u' s ^ 2) / (4 * C) =
          R * ∫ s in (t - τ)..t, u' s ^ 2 := by
        simp only [C, R]
        field_simp [ne_of_gt hL_pos, ne_of_gt hτ, ne_of_gt hS_pos]
      linarith only [hdiv, hcoef]
    linarith only [h1, h2]
  have hRt : R * τ = S := div_mul_cancel₀ S (ne_of_gt hτ)
  have hut1 : Real.log (Gmin / Gb) ≤ u t := Real.log_le_log (div_pos hGmin_pos hGb_pos)
    (div_le_div_of_nonneg_right hG1 (le_of_lt hGb_pos))
  have hut2 : u t ≤ Real.log (Gmax / Gb) := Real.log_le_log (div_pos (lt_of_lt_of_le hGmin_pos hG1) hGb_pos)
    (div_le_div_of_nonneg_right hG2 (le_of_lt hGb_pos))
  by_cases hut0 : u t = 0
  · have hphi0 : phiFn b Gb (u t) = 0 := by simp [phiFn, hut0]
    have hpsi0 : psiFn d α γ Gb (u t) = 0 := by simp [psiFn, hLog, hut0]
    rw [hut0] at hamgm
    rw [hphi0, hpsi0, hut0]
    have hD_ge : η * v t ^ 2 ≤ (a * (c - q) - S * a ^ 2 - C * a ^ 2) * v t ^ 2 := by
      nlinarith only [hD_pos, sq_nonneg (v t)]
    have hring0 : -0 * 0 - q * 0 * 0 + q * (0 + c * 0) * v t - a * (c - q) * v t ^ 2 +
        C * (q * 0 - a * v t) ^ 2 + S * (0 + a * v t) ^ 2 =
        -(a * (c - q) - S * a ^ 2 - C * a ^ 2) * v t ^ 2 := by ring
    rw [hRt]
    linarith only [hamgm, hD_ge, hring0]
  · set kp := phiFn b Gb (u t) / u t
    set ks := psiFn d α γ Gb (u t) / u t
    have hkp := hphi_sec (u t) hut1 hut2 hut0
    have hks := hpsi_sec (u t) hut1 hut2 hut0
    have hphi_eq : phiFn b Gb (u t) = kp * u t := (div_mul_cancel₀ _ hut0).symm
    have hpsi_eq : psiFn d α γ Gb (u t) = ks * u t := (div_mul_cancel₀ _ hut0).symm
    have hquad := quad_dissipation_bound (a := a) (c := c) (q := q) (S := S) (C := C)
      (kpsi_lo := kpsi_lo) (kphi_lo := kphi_lo) (kphi_hi := kphi_hi) (η := η)
      (kphi := kp) (kpsi := ks) (U := u t) (V := v t)
      hS_pos hD_pos (le_of_lt hkphi_lo_pos) hkp.1 hkp.2 hks (le_of_lt hq_pos) hA_lo hA_hi hdet_lo hdet_hi
    rw [hphi_eq, hpsi_eq, hRt]
    have hring : -(ks * u t) * (kp * u t) - q * u t * (ks * u t) + q * (kp * u t + c * u t) * v t -
        a * (c - q) * v t ^ 2 + C * (q * u t - a * v t) ^ 2 + S * (kp * u t + a * v t) ^ 2 =
        -((ks * (kp + q) - S * kp ^ 2 - C * q ^ 2) * u t ^ 2 +
          2 * (-(1 / 2 : ℝ) * q * (kp + c) - S * a * kp + C * q * a) * u t * v t +
          (a * (c - q) - S * a ^ 2 - C * a ^ 2) * v t ^ 2) := by ring
    linarith only [hamgm, hquad, hring]

/-- First-contact comparison. Only the preceding part of the trajectory
is available when estimating the derivative. -/
lemma window_barrier {w : ℝ → ℝ} {T K A : ℝ} (hK : 0 < K) (hA : 0 < A)
    (hc : ContinuousOn w (Set.Icc 0 T)) (h0 : w 0 < A)
    (hd : ∀ s ∈ Set.Ioo 0 T, (∀ r ∈ Set.Icc 0 s, w r ≤ A * Real.exp (K * s)) →
      ∃ z, HasDerivAt w z s ∧ z ≤ K * (A * Real.exp (K * s))) :
    ∀ s ∈ Set.Icc 0 T, w s ≤ A * Real.exp (K * T) := by
  let B := fun s : ℝ => A * Real.exp (K * s)
  have hm : Monotone B := fun _ _ h =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hK.le)) hA.le
  have hcB : Continuous B := by unfold B; fun_prop
  let F := fun s => w s - B s
  have hf : ContinuousOn F (Set.Icc 0 T) := hc.sub hcB.continuousOn
  have hF0 : F 0 < 0 := by simpa [F, B] using sub_neg.mpr h0
  intro t ht
  suffices h : F t < 0 from (sub_neg.mp h).le.trans (hm ht.2)
  by_contra! hbad
  let S := {s ∈ Set.Icc 0 T | 0 ≤ F s}
  have ne : S.Nonempty := ⟨t, ht, hbad⟩
  have bd : BddBelow S := ⟨0, fun _ h => h.1.1⟩
  have cl : IsClosed S := hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  let u := sInf S
  have hu : u ∈ S := cl.csInf_mem ne bd
  have aux : ∀ s ∈ Set.Ioo 0 u, ∃ z, HasDerivAt F z s ∧ z ≤ 0 := by
    intro s hs
    have hsT := lt_of_lt_of_le hs.2 hu.1.2
    have prior : ∀ r ∈ Set.Icc 0 s, w r ≤ B s := by
      intro r hr
      have hfr : F r < 0 := by
        by_contra! hn
        exact (not_le.mpr (lt_of_le_of_lt hr.2 hs.2))
          (csInf_le bd (show r ∈ S from ⟨⟨hr.1, hr.2.trans hsT.le⟩, hn⟩))
      exact (sub_neg.mp hfr).le.trans (hm hr.2)
    obtain ⟨z, hz, hle⟩ := hd s ⟨hs.1, hsT⟩ prior
    have hb : HasDerivAt B (K * (A * Real.exp (K * s))) s := by
      have lin : HasDerivAt (fun x => K * x) K s :=
        ((hasDerivAt_id s).const_mul K).congr_deriv (by ring)
      exact (lin.exp.const_mul A).congr_deriv (by ring)
    exact ⟨_, hz.sub hb, sub_nonpos.mpr hle⟩
  have ha : AntitoneOn F (Set.Icc 0 u) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 u)
    · exact hf.mono (Set.Icc_subset_Icc le_rfl hu.1.2)
    · intro s hs
      rw [interior_Icc] at hs
      obtain ⟨_, hz, _⟩ := aux s hs
      exact hz.differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      obtain ⟨_, hz, hle⟩ := aux s hs
      rwa [hz.deriv]
  exact (not_lt.mpr hu.2) ((ha ⟨le_rfl, hu.1.1⟩ ⟨hu.1.1, le_rfl⟩ hu.1.1).trans_lt hF0)

lemma gronwall_deriv_bound
    {a b c d e α γ τ Gb Ib ρ0 B_del : ℝ} {G I : ℝ → ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e)
    (hα : 0 < α) (hγ : 0 < γ) (hτ : 0 < τ)
    (hEq : IsPositiveEquilibrium a b c d e α γ (Gb, Ib))
    (hρ0_pos : 0 < ρ0) (hρ0_half : ρ0 ≤ Gb / 2) (_hBd : 0 ≤ B_del)
    (hsol : WindowSolution a b c d e α γ τ G I)
    {s : ℝ} (hs : 0 < s)
    (hGd_B : |G (obs hsol s) - Gb| ≤ B_del) (hGd_r : |G (obs hsol s) - Gb| ≤ ρ0) :
    let M_lin := (e + a * (Ib + ρ0)) + a * Gb + d * (γ / (2 * Gb)) + c
    let w := fun x => (G x - Gb) ^ 2 + (I x - Ib) ^ 2
    ∃ w' : ℝ, HasDerivAt w w' s ∧ w' ≤ (2 * M_lin + 1) * w s + M_lin * B_del ^ 2 := by
  intro M_lin w
  have hGb_pos : 0 < Gb := hEq.1
  have hIb_pos : 0 < Ib := hEq.2.1
  have hpos := solutions_positive hb hc hd hα hγ hτ hsol
  have hdG := hsol.2.2.2.1 s hs
  have hdI := (obs_spec hsol (s := s) hs).2
  have hdw : HasDerivAt w
      (2 * (G s - Gb) * (b - e * G s - a * G s * I s) +
        2 * (I s - Ib) * (d * hill α γ (G (obs hsol s)) - c * I s)) s := by
    have h1 : HasDerivAt (fun x => (G x - Gb) ^ 2)
        (2 * (G s - Gb) * (b - e * G s - a * G s * I s)) s := by
      have := (hasDerivAt_pow 2 (G s - Gb)).comp s (hdG.sub_const Gb)
      exact this.congr_deriv (by ring)
    have h2 : HasDerivAt (fun x => (I x - Ib) ^ 2)
        (2 * (I s - Ib) * (d * hill α γ (G (obs hsol s)) - c * I s)) s := by
      have := (hasDerivAt_pow 2 (I s - Ib)).comp s (hdI.sub_const Ib)
      exact this.congr_deriv (by ring)
    exact h1.fun_add h2
  refine ⟨_, hdw, ?_⟩
  have hG_rhs : b - e * G s - a * G s * I s =
      -(e + a * I s) * (G s - Gb) - a * Gb * (I s - Ib) := by linarith only [hEq.2.2.1]
  have hI_rhs : d * hill α γ (G (obs hsol s)) - c * I s =
      d * (hill α γ (G (obs hsol s)) - hill α γ Gb) - c * (I s - Ib) := by linarith only [hEq.2.2.2]
  have hI_nn : 0 ≤ I s := le_of_lt (hpos s (le_of_lt hs)).2
  have hGt_lb : Gb / 2 ≤ G (obs hsol s) := by linarith only [hρ0_half, (abs_le.mp hGd_r).1]
  have hhl := hill_lipschitz_at_eq hd hα hγ hGb_pos hGt_lb
  have hterm1 : 2 * (G s - Gb) * (b - e * G s - a * G s * I s) ≤
      2 * (e + a * (Ib + ρ0)) * (G s - Gb) ^ 2 + a * Gb * ((G s - Gb) ^ 2 + (I s - Ib) ^ 2) := by
    rw [hG_rhs]
    have hcoef1 : -(e + a * I s) ≤ e + a * (Ib + ρ0) := by
      have h1 : 0 ≤ a * I s := mul_nonneg (le_of_lt ha) hI_nn
      have h2 : 0 ≤ a * (Ib + ρ0) := mul_nonneg (le_of_lt ha) (by linarith only [hIb_pos, hρ0_pos])
      linarith only [he, h1, h2]
    have h1 : 2 * (-(e + a * I s)) * (G s - Gb) ^ 2 ≤ 2 * (e + a * (Ib + ρ0)) * (G s - Gb) ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith only [hcoef1]) (sq_nonneg _)
    have hsq2 : -2 * (G s - Gb) * (I s - Ib) ≤ (G s - Gb) ^ 2 + (I s - Ib) ^ 2 := by
      nlinarith only [sq_nonneg ((G s - Gb) + (I s - Ib))]
    have h2 : a * Gb * (-2 * (G s - Gb) * (I s - Ib)) ≤ a * Gb * ((G s - Gb) ^ 2 + (I s - Ib) ^ 2) :=
      mul_le_mul_of_nonneg_left hsq2 (mul_nonneg (le_of_lt ha) (le_of_lt hGb_pos))
    have hexp : 2 * (G s - Gb) * (-(e + a * I s) * (G s - Gb) - a * Gb * (I s - Ib)) =
        2 * (-(e + a * I s)) * (G s - Gb) ^ 2 + a * Gb * (-2 * (G s - Gb) * (I s - Ib)) := by ring
    linarith only [h1, h2, hexp]
  have hterm2 : 2 * (I s - Ib) * (d * hill α γ (G (obs hsol s)) - c * I s) ≤
      d * (γ / (2 * Gb)) * ((I s - Ib) ^ 2 + B_del ^ 2) + 2 * c * (I s - Ib) ^ 2 := by
    rw [hI_rhs]
    have h1 : 2 * (I s - Ib) * (d * (hill α γ (G (obs hsol s)) - hill α γ Gb)) ≤
        2 * |I s - Ib| * (d * ((γ / (2 * Gb)) * B_del)) := by
      have habs : (I s - Ib) * (d * (hill α γ (G (obs hsol s)) - hill α γ Gb)) ≤
          |I s - Ib| * (d * |hill α γ (G (obs hsol s)) - hill α γ Gb|) := by
        have := le_abs_self ((I s - Ib) * (d * (hill α γ (G (obs hsol s)) - hill α γ Gb)))
        rwa [abs_mul, abs_mul, abs_of_pos hd] at this
      have hle2 : |hill α γ (G (obs hsol s)) - hill α γ Gb| ≤ (γ / (2 * Gb)) * B_del :=
        le_trans hhl (mul_le_mul_of_nonneg_left hGd_B (by positivity))
      have hle3 : d * |hill α γ (G (obs hsol s)) - hill α γ Gb| ≤ d * ((γ / (2 * Gb)) * B_del) :=
        mul_le_mul_of_nonneg_left hle2 (le_of_lt hd)
      have hle4 := mul_le_mul_of_nonneg_left hle3 (abs_nonneg (I s - Ib))
      linarith only [habs, hle4]
    have h2 : 2 * |I s - Ib| * B_del ≤ (I s - Ib) ^ 2 + B_del ^ 2 := by
      nlinarith only [sq_nonneg (|I s - Ib| - B_del), sq_abs (I s - Ib)]
    have hcoef : 0 < d * (γ / (2 * Gb)) := by positivity
    have h2' : d * (γ / (2 * Gb)) * (2 * |I s - Ib| * B_del) ≤
        d * (γ / (2 * Gb)) * ((I s - Ib) ^ 2 + B_del ^ 2) :=
      mul_le_mul_of_nonneg_left h2 (le_of_lt hcoef)
    have h3 : -2 * c * (I s - Ib) ^ 2 ≤ 2 * c * (I s - Ib) ^ 2 := by
      have : 0 ≤ c * (I s - Ib) ^ 2 := mul_nonneg (le_of_lt hc) (sq_nonneg _)
      linarith only [this]
    have hexp : 2 * (I s - Ib) * (d * (hill α γ (G (obs hsol s)) - hill α γ Gb) - c * (I s - Ib)) =
        2 * (I s - Ib) * (d * (hill α γ (G (obs hsol s)) - hill α γ Gb)) + (-2 * c * (I s - Ib) ^ 2) := by ring
    have hmul1 : 2 * |I s - Ib| * (d * ((γ / (2 * Gb)) * B_del)) =
        d * (γ / (2 * Gb)) * (2 * |I s - Ib| * B_del) := by ring
    linarith only [h1, h2', h3, hexp, hmul1]
  have hw_eq : w s = (G s - Gb) ^ 2 + (I s - Ib) ^ 2 := rfl
  have hM_def : M_lin = (e + a * (Ib + ρ0)) + a * Gb + d * (γ / (2 * Gb)) + c := rfl
  have haGb : 0 ≤ a * Gb := mul_nonneg (le_of_lt ha) (le_of_lt hGb_pos)
  have hdg : 0 ≤ d * (γ / (2 * Gb)) := by positivity
  have hea : 0 ≤ e + a * (Ib + ρ0) := by
    have : 0 ≤ a * (Ib + ρ0) := mul_nonneg (le_of_lt ha) (by linarith only [hIb_pos, hρ0_pos])
    linarith only [he, this]
  have hG_c : (2 * (e + a * (Ib + ρ0)) + a * Gb) * (G s - Gb) ^ 2 ≤ (2 * M_lin + 1) * (G s - Gb) ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith only [hM_def, haGb, hdg, hc]) (sq_nonneg _)
  have hI_c : (a * Gb + d * (γ / (2 * Gb)) + 2 * c) * (I s - Ib) ^ 2 ≤ (2 * M_lin + 1) * (I s - Ib) ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith only [hM_def, hea, haGb, hdg]) (sq_nonneg _)
  have hB_c : d * (γ / (2 * Gb)) * B_del ^ 2 ≤ M_lin * B_del ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith only [hM_def, hea, haGb, hc]) (sq_nonneg _)
  have hsum_eq : (2 * (e + a * (Ib + ρ0)) * (G s - Gb) ^ 2 + a * Gb * ((G s - Gb) ^ 2 + (I s - Ib) ^ 2)) +
      (d * (γ / (2 * Gb)) * ((I s - Ib) ^ 2 + B_del ^ 2) + 2 * c * (I s - Ib) ^ 2) =
      (2 * (e + a * (Ib + ρ0)) + a * Gb) * (G s - Gb) ^ 2 +
      (a * Gb + d * (γ / (2 * Gb)) + 2 * c) * (I s - Ib) ^ 2 +
      d * (γ / (2 * Gb)) * B_del ^ 2 := by ring
  have hK1_w : (2 * M_lin + 1) * w s = (2 * M_lin + 1) * (G s - Gb) ^ 2 + (2 * M_lin + 1) * (I s - Ib) ^ 2 := by
    rw [hw_eq]; ring
  linarith only [hterm1, hterm2, hG_c, hI_c, hB_c, hsum_eq, hK1_w]

lemma lkVal_two_tau_le
    {a b d α γ τ Gb Ib q R B : ℝ} {G I : ℝ → ℝ}
    (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (hα : 0 < α) (hγ : 0 < γ) (hτ : 0 < τ)
    (hGb_pos : 0 < Gb) (hq_pos : 0 < q) (hR_pos : 0 < R) (_hB_nn : 0 ≤ B)
    (hB_half : B ≤ (Gb / 2) ^ 2)
    (hbox2 : ∀ s ∈ Set.Icc τ (2 * τ), (G s - Gb) ^ 2 + (I s - Ib) ^ 2 ≤ B)
    (hcont_u' : ContinuousOn (fun s => -phiFn b Gb (Real.log (G s / Gb)) - a * (I s - Ib)) (Set.Ici (τ / 2))) :
    let u := fun s => Real.log (G s / Gb)
    let v := fun s => I s - Ib
    let u' := fun s => -phiFn b Gb (u s) - a * v s
    let L := d * γ / 4
    let C_V := L * (4 / Gb ^ 2) + q * (2 / Gb) + a / 2 +
      R * τ ^ 2 * (2 * ((2 * b / Gb ^ 2) ^ 2 + a ^ 2))
    lkVal a d α γ τ Gb q R (τ / 2) u v u' (2 * τ) ≤ C_V * B := by
  intro u v u' L C_V
  have hL_pos : 0 < L := by positivity
  have hG_ge_on : ∀ s ∈ Set.Icc τ (2 * τ), Gb / 2 ≤ G s := by
    intro s hs
    have hws := hbox2 s hs
    have hGr : |G s - Gb| ≤ Gb / 2 :=
      abs_le_of_sq_le_sq (by linarith only [hws, hB_half, sq_nonneg (I s - Ib)]) (by linarith)
    linarith only [(abs_le.mp hGr).1]
  have h2t_mem : 2 * τ ∈ Set.Icc τ (2 * τ) := ⟨by linarith, le_rfl⟩
  have hw2t := hbox2 (2 * τ) h2t_mem
  have hu2t_abs : |u (2 * τ)| ≤ (2 / Gb) * |G (2 * τ) - Gb| :=
    abs_log_div_le hGb_pos (hG_ge_on (2 * τ) h2t_mem)
  have hu2t_sq : u (2 * τ) ^ 2 ≤ (4 / Gb ^ 2) * (G (2 * τ) - Gb) ^ 2 := by
    have h1 : |u (2 * τ)| ^ 2 ≤ ((2 / Gb) * |G (2 * τ) - Gb|) ^ 2 := by
      nlinarith only [hu2t_abs, abs_nonneg (u (2 * τ)),
        mul_nonneg (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) (le_of_lt hGb_pos)) (abs_nonneg (G (2 * τ) - Gb))]
    rw [sq_abs, mul_pow, sq_abs] at h1
    calc u (2 * τ) ^ 2 ≤ (2 / Gb) ^ 2 * (G (2 * τ) - Gb) ^ 2 := h1
      _ = (4 / Gb ^ 2) * (G (2 * τ) - Gb) ^ 2 := by ring
  have ht1 : (∫ s in (0 : ℝ)..(u (2 * τ)), psiFn d α γ Gb s) ≤ L * u (2 * τ) ^ 2 := by
    have hpsi_bd : ∀ s : ℝ, |psiFn d α γ Gb s| ≤ L * |s| := by
      intro s
      have h := psiFn_lipschitz hd hα hγ hGb_pos s 0
      simpa [psiFn, hLog] using h
    calc (∫ s in (0 : ℝ)..(u (2 * τ)), psiFn d α γ Gb s)
        ≤ |∫ s in (0 : ℝ)..(u (2 * τ)), psiFn d α γ Gb s| := le_abs_self _
      _ ≤ L * |u (2 * τ)| * |u (2 * τ) - 0| := by
          have h2 := intervalIntegral.norm_integral_le_of_norm_le_const
            (f := psiFn d α γ Gb) (a := 0) (b := u (2 * τ)) (C := L * |u (2 * τ)|)
            (fun s hs => by
              rw [Real.norm_eq_abs]
              have hs_abs : |s| ≤ |u (2 * τ)| := by
                rw [Set.mem_uIoc] at hs
                rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · rw [abs_of_pos h1, abs_of_pos (lt_of_lt_of_le h1 h2)]; exact h2
                · rw [abs_of_nonpos h2, abs_of_neg (lt_of_lt_of_le h1 h2)]; linarith
              exact le_trans (hpsi_bd s) (mul_le_mul_of_nonneg_left hs_abs (le_of_lt hL_pos)))
          simpa only [Real.norm_eq_abs] using h2
      _ = L * u (2 * τ) ^ 2 := by
          rw [sub_zero, mul_assoc, ← sq, sq_abs]
  have ht2 : -q * u (2 * τ) * v (2 * τ) ≤ q * (2 / Gb) * ((G (2 * τ) - Gb) ^ 2 + (I (2 * τ) - Ib) ^ 2) := by
    have h1 : -q * u (2 * τ) * v (2 * τ) ≤ q * |u (2 * τ)| * |v (2 * τ)| := by
      have := neg_le_abs (q * u (2 * τ) * v (2 * τ))
      rw [abs_mul, abs_mul, abs_of_pos hq_pos] at this
      linarith
    have h2 : |u (2 * τ)| * |v (2 * τ)| ≤ (2 / Gb) * (|G (2 * τ) - Gb| * |I (2 * τ) - Ib|) := by
      calc |u (2 * τ)| * |v (2 * τ)|
          ≤ ((2 / Gb) * |G (2 * τ) - Gb|) * |I (2 * τ) - Ib| :=
            mul_le_mul_of_nonneg_right hu2t_abs (abs_nonneg _)
        _ = (2 / Gb) * (|G (2 * τ) - Gb| * |I (2 * τ) - Ib|) := by ring
    have h3 : |G (2 * τ) - Gb| * |I (2 * τ) - Ib| ≤ (G (2 * τ) - Gb) ^ 2 + (I (2 * τ) - Ib) ^ 2 := by
      nlinarith only [sq_nonneg (|G (2 * τ) - Gb| - |I (2 * τ) - Ib|),
        sq_abs (G (2 * τ) - Gb), sq_abs (I (2 * τ) - Ib)]
    have h23 : |u (2 * τ)| * |v (2 * τ)| ≤ (2 / Gb) * ((G (2 * τ) - Gb) ^ 2 + (I (2 * τ) - Ib) ^ 2) :=
      le_trans h2 (mul_le_mul_of_nonneg_left h3 (by positivity))
    have hq23 := mul_le_mul_of_nonneg_left h23 (le_of_lt hq_pos)
    linarith only [h1, hq23]
  have ht4 : R * (((∫ s in (τ / 2)..(2 * τ), s * u' s ^ 2) - (∫ s in (τ / 2)..(2 * τ - τ), s * u' s ^ 2)) -
      (2 * τ - τ) * ((∫ s in (τ / 2)..(2 * τ), u' s ^ 2) - (∫ s in (τ / 2)..(2 * τ - τ), u' s ^ 2))) ≤
      R * τ ^ 2 * (2 * ((2 * b / Gb ^ 2) ^ 2 + a ^ 2)) * B := by
    rw [lk_int_part_eq hcont_u' (by linarith) hτ]
    have h2t : 2 * τ - τ = τ := by ring
    rw [h2t]
    have hint : IntervalIntegrable (fun s => (s - τ) * u' s ^ 2) MeasureTheory.volume τ (2 * τ) :=
      (((continuousOn_id.sub continuousOn_const).mul (hcont_u'.pow 2)).mono (by
        intro s hs; rw [Set.uIcc_of_le (by linarith)] at hs; show τ / 2 ≤ s; linarith [hs.1])).intervalIntegrable
    have hpt : ∀ s ∈ Set.Icc τ (2 * τ),
        (s - τ) * u' s ^ 2 ≤ τ * (2 * ((2 * b / Gb ^ 2) ^ 2 + a ^ 2) * B) := by
      intro s hs
      have hws := hbox2 s hs
      have hG_ge := hG_ge_on s hs
      have hGp : 0 < G s := by linarith
      have hphi_abs : |phiFn b Gb (u s)| ≤ (2 * b / Gb ^ 2) * |G s - Gb| := by
        have hexp : Real.exp (-u s) = Gb / G s := by
          simp only [u, Real.exp_neg, Real.exp_log (div_pos hGp hGb_pos), inv_div]
        have hpeq : phiFn b Gb (u s) = (b / (Gb * G s)) * (G s - Gb) := by
          simp only [phiFn, hexp]; field_simp [ne_of_gt hGp, ne_of_gt hGb_pos]
        rw [hpeq, abs_mul, abs_of_pos (by positivity)]
        have hinv : b / (Gb * G s) ≤ 2 * b / Gb ^ 2 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith only [mul_pos hb hGb_pos, hG_ge]
        exact mul_le_mul_of_nonneg_right hinv (abs_nonneg _)
      have hu'sq : u' s ^ 2 ≤ 2 * ((2 * b / Gb ^ 2) ^ 2 + a ^ 2) * B := by
        have h1 : u' s ^ 2 ≤ 2 * (phiFn b Gb (u s) ^ 2 + (a * v s) ^ 2) := by
          simp only [u']; nlinarith only [sq_nonneg (phiFn b Gb (u s) - a * v s)]
        have h2 : phiFn b Gb (u s) ^ 2 ≤ (2 * b / Gb ^ 2) ^ 2 * (G s - Gb) ^ 2 := by
          have hsq : |phiFn b Gb (u s)| ^ 2 ≤ ((2 * b / Gb ^ 2) * |G s - Gb|) ^ 2 := by
            nlinarith only [hphi_abs, abs_nonneg (phiFn b Gb (u s)),
              mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * b / Gb ^ 2) (abs_nonneg (G s - Gb))]
          rwa [sq_abs, mul_pow, sq_abs] at hsq
        have hGsq : (G s - Gb) ^ 2 ≤ B := by linarith only [hws, sq_nonneg (I s - Ib)]
        have hIsq : v s ^ 2 ≤ B := by linarith only [hws, sq_nonneg (G s - Gb)]
        nlinarith only [h1, h2, hGsq, hIsq, sq_nonneg (2 * b / Gb ^ 2), sq_nonneg a]
      exact mul_le_mul (by linarith [hs.2]) hu'sq (sq_nonneg _) (le_of_lt hτ)
    have hmono := intervalIntegral.integral_mono_on (by linarith) hint intervalIntegrable_const hpt
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hmul := mul_le_mul_of_nonneg_left hmono (le_of_lt hR_pos)
    have hcalc : R * ((2 * τ - τ) * (τ * (2 * ((2 * b / Gb ^ 2) ^ 2 + a ^ 2) * B))) =
        R * τ ^ 2 * (2 * ((2 * b / Gb ^ 2) ^ 2 + a ^ 2)) * B := by ring
    linarith only [hmul, hcalc]
  unfold lkVal
  have hGsq : (G (2 * τ) - Gb) ^ 2 ≤ B := by linarith only [hw2t, sq_nonneg (I (2 * τ) - Ib)]
  have hIsq : v (2 * τ) ^ 2 ≤ B := by linarith only [hw2t, sq_nonneg (G (2 * τ) - Gb)]
  have h1 : L * u (2 * τ) ^ 2 ≤ L * (4 / Gb ^ 2) * B := by
    have hpos4 : 0 ≤ L * (4 / Gb ^ 2) := by positivity
    nlinarith only [hL_pos, hpos4, hu2t_sq, hGsq]
  have h2 : q * (2 / Gb) * ((G (2 * τ) - Gb) ^ 2 + (I (2 * τ) - Ib) ^ 2) ≤ q * (2 / Gb) * B :=
    mul_le_mul_of_nonneg_left hw2t (by positivity)
  have h3 : (a / 2) * v (2 * τ) ^ 2 ≤ (a / 2) * B :=
    mul_le_mul_of_nonneg_left hIsq (by positivity)
  have hCV_def : C_V = L * (4 / Gb ^ 2) + q * (2 / Gb) + a / 2 +
    R * τ ^ 2 * (2 * ((2 * b / Gb ^ 2) ^ 2 + a ^ 2)) := rfl
  rw [hCV_def]
  linarith only [ht1, ht2, ht4, h1, h2, h3]

lemma stay_in_lk_ball
    {a b c d e α γ τ Gb Ib Gmin Gmax kpsi_lo q R η r_uv : ℝ} {G I : ℝ → ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hα : 0 < α) (hγ : 0 < γ) (hτ : 0 < τ)
    (hEq : IsPositiveEquilibrium a b c d e α γ (Gb, Ib))
    (hGmin_pos : 0 < Gmin) (hGmin_lt : Gmin < Gb) (hGb_lt_Gmax : Gb < Gmax)
    (hkpsi_lo_pos : 0 < kpsi_lo) (hR_pos : 0 < R) (hη_pos : 0 < η)
    (hcoerc : q ^ 2 < a * kpsi_lo)
    (hpsi_sec : ∀ s : ℝ, Real.log (Gmin / Gb) ≤ s → s ≤ Real.log (Gmax / Gb) → s ≠ 0 →
      kpsi_lo ≤ psiFn d α γ Gb s / s)
    (hsol : WindowSolution a b c d e α γ τ G I)
    (hV_dissip : ∀ (t : ℝ), τ / 2 + τ < t → Gmin ≤ G t → G t ≤ Gmax →
      let u := fun s => Real.log (G s / Gb)
      let v := fun s => I s - Ib
      let u' := fun s => -phiFn b Gb (u s) - a * v s
      ∃ V' : ℝ, HasDerivAt (lkVal a d α γ τ Gb q R (τ / 2) u v u') V' t ∧
        V' ≤ -η * (u t ^ 2 + v t ^ 2))
    (huv_box : ∀ G_val I_val : ℝ, 0 < G_val →
      Real.log (G_val / Gb) ^ 2 + (I_val - Ib) ^ 2 ≤ r_uv ^ 2 →
      Gmin ≤ G_val ∧ G_val ≤ Gmax)
    (hG2t_box : Gmin ≤ G (2 * τ) ∧ G (2 * τ) ≤ Gmax)
    (hcont_u : ContinuousOn (fun s => Real.log (G s / Gb)) (Set.Ici (τ / 2)))
    (hcont_v : ContinuousOn (fun s => I s - Ib) (Set.Ici (τ / 2)))
    (hcont_u' : ContinuousOn (fun s => -phiFn b Gb (Real.log (G s / Gb)) - a * (I s - Ib)) (Set.Ici (τ / 2)))
    (hV2tau_lt : lkVal a d α γ τ Gb q R (τ / 2) (fun s => Real.log (G s / Gb)) (fun s => I s - Ib)
      (fun s => -phiFn b Gb (Real.log (G s / Gb)) - a * (I s - Ib)) (2 * τ) <
      (a * kpsi_lo - q ^ 2) / (2 * (a + kpsi_lo)) * r_uv ^ 2) :
    ∀ t : ℝ, 2 * τ ≤ t → Real.log (G t / Gb) ^ 2 + (I t - Ib) ^ 2 < r_uv ^ 2 := by
  have hGb_pos : 0 < Gb := hEq.1
  have hpos := solutions_positive hb hc hd hα hγ hτ hsol
  set u := fun s => Real.log (G s / Gb)
  set v := fun s => I s - Ib
  set u' := fun s => -phiFn b Gb (u s) - a * v s
  set umin := Real.log (Gmin / Gb)
  set umax := Real.log (Gmax / Gb)
  have humin_neg : umin < 0 := Real.log_neg (div_pos hGmin_pos hGb_pos) ((div_lt_one hGb_pos).mpr hGmin_lt)
  have humax_pos : 0 < umax := Real.log_pos ((one_lt_div hGb_pos).mpr hGb_lt_Gmax)
  set μ := (a * kpsi_lo - q ^ 2) / (2 * (a + kpsi_lo))
  have hμ_pos : 0 < μ := div_pos (by linarith only [hcoerc]) (by linarith only [ha, hkpsi_lo_pos])
  by_contra hex
  push Not at hex
  obtain ⟨t1, ht1_ge, ht1_big⟩ := hex
  let S_ex : Set ℝ := {t : ℝ | 2 * τ ≤ t ∧ r_uv ^ 2 ≤ u t ^ 2 + v t ^ 2}
  have hS_ne : S_ex.Nonempty := ⟨t1, ht1_ge, ht1_big⟩
  have hS_bdd : BddBelow S_ex := ⟨2 * τ, fun t ht => ht.1⟩
  set tstar := sInf S_ex
  have hcont_uv : ContinuousOn (fun s => u s ^ 2 + v s ^ 2) (Set.Ici (2 * τ)) :=
    ((hcont_u.mono (fun s hs => by have : 2 * τ ≤ s := hs; show τ / 2 ≤ s; linarith only [this, hτ])).pow 2).add
    ((hcont_v.mono (fun s hs => by have : 2 * τ ≤ s := hs; show τ / 2 ≤ s; linarith only [this, hτ])).pow 2)
  have hS_cl : IsClosed S_ex :=
    hcont_uv.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Ici
  have htstar_mem : tstar ∈ S_ex := hS_cl.csInf_mem hS_ne hS_bdd
  have hu2t_mem : umin ≤ u (2 * τ) ∧ u (2 * τ) ≤ umax :=
    ⟨Real.log_le_log (div_pos hGmin_pos hGb_pos) (div_le_div_of_nonneg_right hG2t_box.1 (le_of_lt hGb_pos)),
     Real.log_le_log (div_pos (hpos (2 * τ) (by linarith)).1 hGb_pos) (div_le_div_of_nonneg_right hG2t_box.2 (le_of_lt hGb_pos))⟩
  have hcoerc2t := (lkVal_coercive (v := v) ha hd hα hγ hGb_pos hτ (le_of_lt hR_pos) hkpsi_lo_pos hcoerc
    (le_of_lt humin_neg) (le_of_lt humax_pos)
    hcont_u' (by linarith) hu2t_mem.1 hu2t_mem.2 hpsi_sec).2
  have h2t_lt : u (2 * τ) ^ 2 + v (2 * τ) ^ 2 < r_uv ^ 2 := by
    nlinarith only [hμ_pos, hcoerc2t, hV2tau_lt]
  have htstar_gt : 2 * τ < tstar := lt_of_le_of_ne htstar_mem.1 (by
    intro h; rw [← h] at htstar_mem; linarith [htstar_mem.2])
  have huv_le : ∀ t ∈ Set.Icc (2 * τ) tstar, u t ^ 2 + v t ^ 2 ≤ r_uv ^ 2 := by
    intro t ht
    rcases eq_or_lt_of_le ht.2 with rfl | hlt_t
    · by_contra hgt
      push Not at hgt
      have hcat : ContinuousAt (fun s => u s ^ 2 + v s ^ 2) tstar :=
        (hcont_uv tstar (le_of_lt htstar_gt)).continuousAt (Ici_mem_nhds htstar_gt)
      have hev := (tendsto_order.mp hcat.tendsto).1 (r_uv ^ 2) hgt
      rw [Metric.eventually_nhds_iff] at hev
      obtain ⟨r, hr, hprop⟩ := hev
      let y := max (2 * τ) (tstar - r / 2)
      have hy1 : 2 * τ ≤ y := le_max_left _ _
      have hy2 : y < tstar := max_lt htstar_gt (by linarith)
      have hdist : dist y tstar < r := by
        rw [Real.dist_eq, abs_of_neg (by linarith)]
        have : tstar - r / 2 ≤ y := le_max_right _ _
        linarith
      exact not_lt_of_ge (csInf_le hS_bdd ⟨hy1, le_of_lt (hprop hdist)⟩) hy2
    · by_contra hgt
      push Not at hgt
      exact not_lt_of_ge (csInf_le hS_bdd ⟨ht.1, le_of_lt hgt⟩) hlt_t
  have hV_anti : AntitoneOn (lkVal a d α γ τ Gb q R (τ / 2) u v u') (Set.Icc (2 * τ) tstar) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc (2 * τ) tstar)
    · intro t ht
      have hGb := huv_box (G t) (I t) (hpos t (by linarith [ht.1])).1 (huv_le t ht)
      obtain ⟨V', hVd, _⟩ := hV_dissip t (by linarith [ht.1]) hGb.1 hGb.2
      exact hVd.continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have hGb := huv_box (G t) (I t) (hpos t (by linarith [ht.1])).1
        (huv_le t ⟨le_of_lt ht.1, le_of_lt ht.2⟩)
      obtain ⟨V', hVd, _⟩ := hV_dissip t (by linarith [ht.1]) hGb.1 hGb.2
      exact hVd.differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have hGb := huv_box (G t) (I t) (hpos t (by linarith [ht.1])).1
        (huv_le t ⟨le_of_lt ht.1, le_of_lt ht.2⟩)
      obtain ⟨V', hVd, hle⟩ := hV_dissip t (by linarith [ht.1]) hGb.1 hGb.2
      rw [hVd.deriv]
      nlinarith only [hle, hη_pos, sq_nonneg (u t), sq_nonneg (v t)]
  have hVt_le := hV_anti ⟨le_rfl, le_of_lt htstar_gt⟩ ⟨le_of_lt htstar_gt, le_rfl⟩ (le_of_lt htstar_gt)
  have hGt_box := huv_box (G tstar) (I tstar) (hpos tstar (by linarith)).1
    (huv_le tstar ⟨le_of_lt htstar_gt, le_rfl⟩)
  have hut_mem : umin ≤ u tstar ∧ u tstar ≤ umax :=
    ⟨Real.log_le_log (div_pos hGmin_pos hGb_pos) (div_le_div_of_nonneg_right hGt_box.1 (le_of_lt hGb_pos)),
     Real.log_le_log (div_pos (hpos tstar (by linarith)).1 hGb_pos) (div_le_div_of_nonneg_right hGt_box.2 (le_of_lt hGb_pos))⟩
  have hcoerc_t := (lkVal_coercive (v := v) ha hd hα hγ hGb_pos hτ (le_of_lt hR_pos) hkpsi_lo_pos hcoerc
    (le_of_lt humin_neg) (le_of_lt humax_pos)
    hcont_u' (by linarith) hut_mem.1 hut_mem.2 hpsi_sec).2
  have hcontra : μ * r_uv ^ 2 ≤ lkVal a d α γ τ Gb q R (τ / 2) u v u' tstar :=
    le_trans (mul_le_mul_of_nonneg_left htstar_mem.2 (le_of_lt hμ_pos)) hcoerc_t
  linarith only [hVt_le, hV2tau_lt, hcontra]

lemma lyapunov_stability_of_lk
    {a b c d e α γ τ Gb Ib Gmin Gmax kpsi_lo q R η : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e)
    (hα : 0 < α) (hγ : 0 < γ) (hτ : 0 < τ)
    (hEq : IsPositiveEquilibrium a b c d e α γ (Gb, Ib))
    (hGmin_pos : 0 < Gmin) (hGmin_lt : Gmin < Gb) (hGb_lt_Gmax : Gb < Gmax)
    (hkpsi_lo_pos : 0 < kpsi_lo) (hq_pos : 0 < q) (hR_pos : 0 < R) (hη_pos : 0 < η)
    (hcoerc : q ^ 2 < a * kpsi_lo)
    (hpsi_sec : ∀ s : ℝ, Real.log (Gmin / Gb) ≤ s → s ≤ Real.log (Gmax / Gb) → s ≠ 0 →
      kpsi_lo ≤ psiFn d α γ Gb s / s)
    (hV_dissip : ∀ (G I : ℝ → ℝ), WindowSolution a b c d e α γ τ G I →
      ∀ (tbase t : ℝ), 0 < tbase → tbase + τ < t →
      Gmin ≤ G t → G t ≤ Gmax →
      let u := fun s => Real.log (G s / Gb)
      let v := fun s => I s - Ib
      let u' := fun s => -phiFn b Gb (u s) - a * v s
      ∃ V' : ℝ, HasDerivAt (lkVal a d α γ τ Gb q R tbase u v u') V' t ∧
        V' ≤ -η * (u t ^ 2 + v t ^ 2)) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ G I : ℝ → ℝ, WindowSolution a b c d e α γ τ G I →
        (∀ s ∈ Set.Icc (-τ) 0, |G s - Gb| < δ ∧ |I s - Ib| < δ) →
        ∀ t : ℝ, 0 ≤ t → |G t - Gb| < ε ∧ |I t - Ib| < ε := by
  intro ε hε
  have hGb_pos : 0 < Gb := hEq.1
  have hIb_pos : 0 < Ib := hEq.2.1
  set umin := Real.log (Gmin / Gb)
  set umax := Real.log (Gmax / Gb)
  have humin_neg : umin < 0 := Real.log_neg (div_pos hGmin_pos hGb_pos) ((div_lt_one hGb_pos).mpr hGmin_lt)
  have humax_pos : 0 < umax := Real.log_pos ((one_lt_div hGb_pos).mpr hGb_lt_Gmax)
  set L := d * γ / 4
  have hL_pos : 0 < L := by positivity
  set μ := (a * kpsi_lo - q ^ 2) / (2 * (a + kpsi_lo))
  have hμ_pos : 0 < μ := div_pos (by linarith only [hcoerc]) (by linarith only [ha, hkpsi_lo_pos])
  obtain ⟨r_u_box, hr_u_box_def⟩ : ∃ x : ℝ, x = min (min (-umin / 2) (umax / 2)) 1 := ⟨_, rfl⟩
  have hr_u_box : 0 < r_u_box := by
    rw [hr_u_box_def]; exact lt_min (lt_min (by linarith only [humin_neg]) (by linarith only [humax_pos])) zero_lt_one
  obtain ⟨r_uv, hr_uv_def⟩ : ∃ x : ℝ, x = min (min r_u_box (ε / (6 * Gb))) (ε / 2) := ⟨_, rfl⟩
  have hr_uv_pos : 0 < r_uv := by
    rw [hr_uv_def]; exact lt_min (lt_min hr_u_box (by positivity)) (by linarith)
  have huv_implies : ∀ G_val I_val : ℝ, 0 < G_val →
      Real.log (G_val / Gb) ^ 2 + (I_val - Ib) ^ 2 ≤ r_uv ^ 2 →
      Gmin ≤ G_val ∧ G_val ≤ Gmax ∧ |G_val - Gb| < ε ∧ |I_val - Ib| < ε := by
    intro G_val I_val hGp hle
    set uval := Real.log (G_val / Gb)
    have hu_abs : |uval| ≤ r_uv :=
      abs_le_of_sq_le_sq (by linarith only [hle, sq_nonneg (I_val - Ib)]) (le_of_lt hr_uv_pos)
    have hv_abs : |I_val - Ib| ≤ r_uv :=
      abs_le_of_sq_le_sq (by linarith only [hle, sq_nonneg uval]) (le_of_lt hr_uv_pos)
    have hu_box : umin ≤ uval ∧ uval ≤ umax := by
      have h1 : |uval| ≤ r_u_box := le_trans hu_abs (by rw [hr_uv_def]; exact le_trans (min_le_left _ _) (min_le_left _ _))
      have h2 : r_u_box ≤ -umin / 2 := by rw [hr_u_box_def]; exact le_trans (min_le_left _ _) (min_le_left _ _)
      have h3 : r_u_box ≤ umax / 2 := by rw [hr_u_box_def]; exact le_trans (min_le_left _ _) (min_le_right _ _)
      have hab := abs_le.mp h1
      exact ⟨by linarith, by linarith⟩
    have hG_lo : Gmin ≤ G_val := by
      have := Real.exp_le_exp.mpr hu_box.1
      rw [Real.exp_log (div_pos hGmin_pos hGb_pos), Real.exp_log (div_pos hGp hGb_pos)] at this
      exact (div_le_div_iff_of_pos_right hGb_pos).mp this
    have hG_hi : G_val ≤ Gmax := by
      have hGmax_pos : 0 < Gmax := lt_trans hGb_pos hGb_lt_Gmax
      have := Real.exp_le_exp.mpr hu_box.2
      rw [Real.exp_log (div_pos hGp hGb_pos), Real.exp_log (div_pos hGmax_pos hGb_pos)] at this
      exact (div_le_div_iff_of_pos_right hGb_pos).mp this
    have hG_eps : |G_val - Gb| < ε := by
      have h1 : |uval| ≤ 1 := le_trans hu_abs (by
        rw [hr_uv_def]; exact le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (by rw [hr_u_box_def]; exact min_le_right _ _)))
      have h2 : |uval| ≤ ε / (6 * Gb) := le_trans hu_abs (by rw [hr_uv_def]; exact le_trans (min_le_left _ _) (min_le_right _ _))
      have hG_eq : G_val - Gb = Gb * (Real.exp uval - 1) := by
        simp only [uval, Real.exp_log (div_pos hGp hGb_pos)]
        field_simp [ne_of_gt hGb_pos]
      rw [hG_eq, abs_mul, abs_of_pos hGb_pos]
      calc Gb * |Real.exp uval - 1| ≤ Gb * (3 * |uval|) :=
            mul_le_mul_of_nonneg_left (exp_sub_one_abs_le h1) (le_of_lt hGb_pos)
        _ ≤ Gb * (3 * (ε / (6 * Gb))) := by
            apply mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by norm_num)) (le_of_lt hGb_pos)
        _ = ε / 2 := by field_simp [ne_of_gt hGb_pos]; ring
        _ < ε := by linarith
    have hI_eps : |I_val - Ib| < ε := by
      have : r_uv ≤ ε / 2 := by rw [hr_uv_def]; exact min_le_right _ _
      linarith
    exact ⟨hG_lo, hG_hi, hG_eps, hI_eps⟩
  obtain ⟨ρ0, hρ0_def⟩ : ∃ x : ℝ,
      x = min (min (Gb / 2) (Ib / 2)) (min (min (ε / 2) 1) (min (Gb - Gmin) (Gmax - Gb))) := ⟨_, rfl⟩
  have hρ0_pos : 0 < ρ0 := by
    rw [hρ0_def]
    exact lt_min (lt_min (by linarith) (by linarith))
      (lt_min (lt_min (by linarith) zero_lt_one) (lt_min (by linarith) (by linarith)))
  have hρ0_half : ρ0 ≤ Gb / 2 := by rw [hρ0_def]; exact le_trans (min_le_left _ _) (min_le_left _ _)
  have hρ0_eps : ρ0 ≤ ε / 2 := by
    rw [hρ0_def]; exact le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
  have hρ0_lo : ρ0 ≤ Gb - Gmin := by
    rw [hρ0_def]; exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hρ0_hi : ρ0 ≤ Gmax - Gb := by
    rw [hρ0_def]; exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  obtain ⟨M_lin, hM_def⟩ : ∃ x : ℝ, x = (e + a * (Ib + ρ0)) + a * Gb + d * (γ / (2 * Gb)) + c := ⟨_, rfl⟩
  have hM_pos : 0 < M_lin := by rw [hM_def]; positivity
  obtain ⟨K1, hK1_def⟩ : ∃ x : ℝ, x = 2 * M_lin + 1 := ⟨_, rfl⟩
  have hK1_pos : 0 < K1 := by rw [hK1_def]; linarith only [hM_pos]
  obtain ⟨E2, hE2_def⟩ : ∃ x : ℝ, x = 3 * Real.exp ((K1 + M_lin) * (2 * τ)) := ⟨_, rfl⟩
  have hE2_pos : 0 < E2 := by rw [hE2_def]; positivity
  obtain ⟨C_V, hCV_def⟩ : ∃ x : ℝ,
      x = L * (4 / Gb ^ 2) + q * (2 / Gb) + a / 2 + R * τ ^ 2 * (2 * ((2 * b / Gb ^ 2) ^ 2 + a ^ 2)) := ⟨_, rfl⟩
  have hCV_pos : 0 < C_V := by rw [hCV_def]; positivity
  obtain ⟨δ, hδ_def⟩ : ∃ x : ℝ,
      x = min (min (ρ0 / 2) (ρ0 / (2 * Real.sqrt E2 + 2)))
        (Real.sqrt (μ * r_uv ^ 2 / (2 * C_V * (E2 + 1)))) := ⟨_, rfl⟩
  have hδ_pos : 0 < δ := by
    rw [hδ_def]
    exact lt_min (lt_min (by linarith only [hρ0_pos]) (by positivity))
      (Real.sqrt_pos.mpr (by positivity))
  refine ⟨δ, hδ_pos, fun G I hsol hhist => ?_⟩
  have hpos := solutions_positive hb hc hd hα hγ hτ hsol
  set w := fun s => (G s - Gb) ^ 2 + (I s - Ib) ^ 2
  have hw_deriv : ∀ B_del : ℝ, 0 ≤ B_del →
      ∀ s : ℝ, 0 < s → |G s - Gb| ≤ ρ0 → |I s - Ib| ≤ ρ0 →
      |G (obs hsol s) - Gb| ≤ B_del → |G (obs hsol s) - Gb| ≤ ρ0 →
      ∃ w' : ℝ, HasDerivAt w w' s ∧ w' ≤ K1 * w s + M_lin * B_del ^ 2 := by
    intro B_del hBd s hs _ _ hGd_B hGd_r
    have h := gronwall_deriv_bound ha hb hc hd he hα hγ hτ hEq hρ0_pos hρ0_half hBd hsol hs hGd_B hGd_r
    dsimp only at h
    rwa [← hM_def, ← hK1_def] at h
  have hδE2_lt : E2 * δ ^ 2 < ρ0 ^ 2 := by
    have h1 : δ ≤ ρ0 / (2 * Real.sqrt E2 + 2) := by
      rw [hδ_def]; exact le_trans (min_le_left _ _) (min_le_right _ _)
    have h2 : Real.sqrt E2 * δ < ρ0 / 2 := by
      have hden : 0 < 2 * Real.sqrt E2 + 2 := by linarith [Real.sqrt_nonneg E2]
      have h3 : Real.sqrt E2 * (ρ0 / (2 * Real.sqrt E2 + 2)) < ρ0 / 2 := by
        rw [mul_div_assoc', div_lt_div_iff₀ hden (by norm_num)]
        nlinarith only [hρ0_pos, Real.sqrt_nonneg E2]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg E2)) h3
    have h3 : (Real.sqrt E2 * δ) ^ 2 < (ρ0 / 2) ^ 2 := by
      nlinarith only [h2, hρ0_pos, mul_nonneg (Real.sqrt_nonneg E2) (le_of_lt hδ_pos)]
    rw [mul_pow, Real.sq_sqrt (le_of_lt hE2_pos)] at h3
    nlinarith only [h3, hρ0_pos]
  have hw0_le : w 0 ≤ 2 * δ ^ 2 := by
    have h0 := hhist 0 ⟨by linarith, le_rfl⟩
    have h1 : (G 0 - Gb) ^ 2 < δ ^ 2 := by nlinarith only [h0.1, sq_abs (G 0 - Gb), abs_nonneg (G 0 - Gb)]
    have h2 : (I 0 - Ib) ^ 2 < δ ^ 2 := by nlinarith only [h0.2, sq_abs (I 0 - Ib), abs_nonneg (I 0 - Ib)]
    linarith only [h1, h2]
  have hbox : ∀ s ∈ Set.Icc 0 (2 * τ), w s ≤ E2 * δ ^ 2 := by
    have hsub : Set.Icc 0 (2 * τ) ⊆ Set.Ici (-τ) := by
      intro s hs
      exact le_trans (neg_nonpos.mpr hτ.le) hs.1
    have hcW : ContinuousOn w (Set.Icc 0 (2 * τ)) :=
      (((hsol.1.mono hsub).sub continuousOn_const).pow 2).add
        (((hsol.2.1.mono hsub).sub continuousOn_const).pow 2)
    have hK : 0 < K1 + M_lin := by positivity
    have hA : 0 < 3 * δ ^ 2 := by positivity
    have h0 : w 0 < 3 * δ ^ 2 := by nlinarith only [hw0_le, sq_pos_of_pos hδ_pos]
    have eq : E2 * δ ^ 2 = 3 * δ ^ 2 * Real.exp ((K1 + M_lin) * (2 * τ)) := by
      rw [hE2_def]; ring
    rw [eq]
    apply window_barrier hK hA hcW h0
    intro s hs prior
    let B := 3 * δ ^ 2 * Real.exp ((K1 + M_lin) * s)
    have hB : 0 ≤ B := mul_nonneg hA.le (Real.exp_pos _).le
    have hBr : B ≤ ρ0 ^ 2 := by
      apply le_trans _ hδE2_lt.le
      rw [eq]
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2.le hK.le)) hA.le
    have hw : w s ≤ B := prior s ⟨hs.1.le, le_rfl⟩
    have hGd : (G (obs hsol s) - Gb) ^ 2 ≤ B := by
      have hr := (obs_spec hsol hs.1).1
      rcases le_total (obs hsol s) 0 with hn | hp
      · have hh := (hhist (obs hsol s) ⟨by linarith only [hr.1, hs.1], hn⟩).1
        have h1 : δ ^ 2 ≤ B := by
          have hex := Real.one_le_exp (mul_nonneg hK.le hs.1.le)
          unfold B
          nlinarith only [mul_le_mul_of_nonneg_left hex hA.le, sq_nonneg δ]
        exact le_trans (by nlinarith only [hh, sq_abs (G (obs hsol s) - Gb), abs_nonneg (G (obs hsol s) - Gb)]) h1
      · have hw' : w (obs hsol s) ≤ B := prior _ ⟨hp, hr.2⟩
        exact le_trans (le_add_of_nonneg_right (sq_nonneg _)) hw'
    have hGr : |G s - Gb| ≤ ρ0 :=
      abs_le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg _)).trans (hw.trans hBr)) hρ0_pos.le
    have hIr : |I s - Ib| ≤ ρ0 :=
      abs_le_of_sq_le_sq ((le_add_of_nonneg_left (sq_nonneg _)).trans (hw.trans hBr)) hρ0_pos.le
    have hdel : |G (obs hsol s) - Gb| ≤ Real.sqrt B := by
      simpa only [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hGd
    obtain ⟨z, hz, hle⟩ := hw_deriv _ (Real.sqrt_nonneg B) s hs.1 hGr hIr hdel
      (abs_le_of_sq_le_sq (hGd.trans hBr) hρ0_pos.le)
    refine ⟨z, hz, hle.trans ?_⟩
    rw [Real.sq_sqrt hB, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hw hK1_pos.le) le_rfl
  have hbox2 : ∀ s ∈ Set.Icc τ (2 * τ), w s ≤ E2 * δ ^ 2 :=
    fun s hs => hbox s ⟨hτ.le.trans hs.1, hs.2⟩
  set u := fun s => Real.log (G s / Gb)
  set v := fun s => I s - Ib
  set u' := fun s => -phiFn b Gb (u s) - a * v s
  set tbase := τ / 2
  have hcont_u : ContinuousOn u (Set.Ici tbase) := by
    have hG_cont : ContinuousOn (fun s => G s / Gb) (Set.Ici tbase) :=
      (hsol.1.mono (fun s hs => by have : τ / 2 ≤ s := hs; show -τ ≤ s; linarith only [this, hτ])).div_const Gb
    exact hG_cont.log (fun s hs => ne_of_gt (div_pos (hpos s (by have : τ / 2 ≤ s := hs; linarith only [this, hτ])).1 hGb_pos))
  have hcont_v : ContinuousOn v (Set.Ici tbase) :=
    (hsol.2.1.mono (fun s hs => by have : τ / 2 ≤ s := hs; show -τ ≤ s; linarith only [this, hτ])).sub continuousOn_const
  have hcont_u' : ContinuousOn u' (Set.Ici tbase) := by
    unfold u' phiFn
    exact (continuousOn_const.mul
      (continuousOn_const.sub (Real.continuous_exp.comp_continuousOn hcont_u.neg))).neg.sub
      (continuousOn_const.mul hcont_v)
  have hV2tau_lt : lkVal a d α γ τ Gb q R tbase u v u' (2 * τ) < μ * r_uv ^ 2 := by
    have hB_half : E2 * δ ^ 2 ≤ (Gb / 2) ^ 2 := by nlinarith only [hδE2_lt, hρ0_pos, hρ0_half]
    have hV_le : lkVal a d α γ τ Gb q R tbase u v u' (2 * τ) ≤ C_V * (E2 * δ ^ 2) := by
      have h := lkVal_two_tau_le ha hb hd hα hγ hτ hGb_pos hq_pos hR_pos
        (mul_nonneg (le_of_lt hE2_pos) (sq_nonneg δ)) hB_half hbox2 hcont_u'
      dsimp only at h
      rwa [← hCV_def] at h
    have hδ_V : δ ^ 2 ≤ μ * r_uv ^ 2 / (2 * C_V * (E2 + 1)) := by
      have h1 : δ ≤ Real.sqrt (μ * r_uv ^ 2 / (2 * C_V * (E2 + 1))) := by
        rw [hδ_def]; exact min_le_right _ _
      have h2 : δ ^ 2 ≤ (Real.sqrt (μ * r_uv ^ 2 / (2 * C_V * (E2 + 1)))) ^ 2 := by
        nlinarith only [h1, hδ_pos, Real.sqrt_nonneg (μ * r_uv ^ 2 / (2 * C_V * (E2 + 1)))]
      have harg_nn : 0 ≤ μ * r_uv ^ 2 / (2 * C_V * (E2 + 1)) :=
        div_nonneg (mul_nonneg (le_of_lt hμ_pos) (sq_nonneg r_uv))
          (mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hCV_pos)) (by linarith only [hE2_pos]))
      rwa [Real.sq_sqrt harg_nn] at h2
    have hprod : C_V * (E2 * δ ^ 2) < μ * r_uv ^ 2 := by
      have h1 : C_V * (E2 * δ ^ 2) ≤ C_V * E2 * (μ * r_uv ^ 2 / (2 * C_V * (E2 + 1))) := by
        have := mul_le_mul_of_nonneg_left hδ_V (mul_nonneg (le_of_lt hCV_pos) (le_of_lt hE2_pos))
        linarith only [this]
      have h2 : C_V * E2 * (μ * r_uv ^ 2 / (2 * C_V * (E2 + 1))) < μ * r_uv ^ 2 := by
        have hden : 0 < 2 * C_V * (E2 + 1) := by nlinarith only [hCV_pos, hE2_pos]
        rw [mul_div_assoc', div_lt_iff₀ hden]
        have hpos_mr : 0 < μ * r_uv ^ 2 := mul_pos hμ_pos (sq_pos_of_pos hr_uv_pos)
        nlinarith only [mul_pos hCV_pos hpos_mr, hE2_pos]
      linarith only [h1, h2]
    linarith only [hV_le, hprod]
  have hG2t_box : Gmin ≤ G (2 * τ) ∧ G (2 * τ) ≤ Gmax := by
    have hws := lt_of_le_of_lt (hbox2 (2 * τ) ⟨by linarith, le_rfl⟩) hδE2_lt
    have hGr : |G (2 * τ) - Gb| ≤ ρ0 :=
      abs_le_of_sq_le_sq (by linarith only [hws, sq_nonneg (I (2 * τ) - Ib)]) (le_of_lt hρ0_pos)
    exact ⟨by linarith only [hρ0_lo, (abs_le.mp hGr).1], by linarith only [hρ0_hi, (abs_le.mp hGr).2]⟩
  have hstay_inf : ∀ t : ℝ, 2 * τ ≤ t → u t ^ 2 + v t ^ 2 < r_uv ^ 2 :=
    stay_in_lk_ball ha hb hc hd hα hγ hτ hEq hGmin_pos hGmin_lt hGb_lt_Gmax
      hkpsi_lo_pos hR_pos hη_pos hcoerc hpsi_sec hsol
      (fun t ht hG1 hG2 => hV_dissip G I hsol (τ / 2) t (by linarith only [hτ]) ht hG1 hG2)
      (fun G_val I_val hGp hle => ⟨(huv_implies G_val I_val hGp hle).1, (huv_implies G_val I_val hGp hle).2.1⟩)
      hG2t_box hcont_u hcont_v hcont_u' hV2tau_lt
  intro t ht
  by_cases ht1 : t ≤ τ
  · have hws : w t < ρ0 ^ 2 :=
      lt_of_le_of_lt (hbox t ⟨ht, by linarith only [ht1, hτ]⟩) hδE2_lt
    have hGr : |G t - Gb| ≤ ρ0 := abs_le_of_sq_le_sq (by linarith only [hws, sq_nonneg (I t - Ib)]) (le_of_lt hρ0_pos)
    have hIr : |I t - Ib| ≤ ρ0 := abs_le_of_sq_le_sq (by linarith only [hws, sq_nonneg (G t - Gb)]) (le_of_lt hρ0_pos)
    exact ⟨by linarith only [hGr, hρ0_eps, hε], by linarith only [hIr, hρ0_eps, hε]⟩
  · by_cases ht2 : t ≤ 2 * τ
    · have hws : w t < ρ0 ^ 2 := lt_of_le_of_lt (hbox2 t ⟨le_of_not_ge ht1, ht2⟩) hδE2_lt
      have hGr : |G t - Gb| ≤ ρ0 := abs_le_of_sq_le_sq (by linarith only [hws, sq_nonneg (I t - Ib)]) (le_of_lt hρ0_pos)
      have hIr : |I t - Ib| ≤ ρ0 := abs_le_of_sq_le_sq (by linarith only [hws, sq_nonneg (G t - Gb)]) (le_of_lt hρ0_pos)
      exact ⟨by linarith only [hGr, hρ0_eps, hε], by linarith only [hIr, hρ0_eps, hε]⟩
    · have hlt := hstay_inf t (le_of_not_ge ht2)
      have hres := huv_implies (G t) (I t) (hpos t ht).1 (le_of_lt hlt)
      exact ⟨hres.2.2.1, hres.2.2.2⟩

lemma global_attractivity_of_lk
    {a b c d e α γ τ Gb Ib Imax Gmin Imin Gmax kpsi_lo q R η : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e)
    (hα : 0 < α) (hγ : 0 < γ) (hτ : 0 < τ)
    (hEq : IsPositiveEquilibrium a b c d e α γ (Gb, Ib))
    (hImax : d / c < Imax) (hGmin_pos : 0 < Gmin) (hGmin_lt : Gmin < Gb)
    (hGb_lt_Gmax : Gb < Gmax)
    (hGmin_box : Gmin < b / (e + a * Imax))
    (hImin_pos : 0 < Imin) (hImin_box : Imin < (d / c) * hill α γ Gmin)
    (hGmax_box : b / (e + a * Imin) < Gmax)
    (hkpsi_lo_pos : 0 < kpsi_lo) (hR_pos : 0 < R) (hη_pos : 0 < η)
    (hcoerc : q ^ 2 < a * kpsi_lo)
    (hpsi_sec : ∀ s : ℝ, Real.log (Gmin / Gb) ≤ s → s ≤ Real.log (Gmax / Gb) → s ≠ 0 →
      kpsi_lo ≤ psiFn d α γ Gb s / s)
    (hV_dissip : ∀ (G I : ℝ → ℝ), WindowSolution a b c d e α γ τ G I →
      ∀ (tbase t : ℝ), 0 < tbase → tbase + τ < t →
      Gmin ≤ G t → G t ≤ Gmax →
      let u := fun s => Real.log (G s / Gb)
      let v := fun s => I s - Ib
      let u' := fun s => -phiFn b Gb (u s) - a * v s
      ∃ V' : ℝ, HasDerivAt (lkVal a d α γ τ Gb q R tbase u v u') V' t ∧
        V' ≤ -η * (u t ^ 2 + v t ^ 2)) :
    ∀ G I : ℝ → ℝ, WindowSolution a b c d e α γ τ G I →
      Filter.Tendsto G Filter.atTop (nhds Gb) ∧ Filter.Tendsto I Filter.atTop (nhds Ib) := by
  intro G I hsol
  have hGb_pos : 0 < Gb := hEq.1
  have hIb_pos : 0 < Ib := hEq.2.1
  set umin := Real.log (Gmin / Gb)
  set umax := Real.log (Gmax / Gb)
  have humin_neg : umin < 0 := Real.log_neg (div_pos hGmin_pos hGb_pos) ((div_lt_one hGb_pos).mpr hGmin_lt)
  have humax_pos : 0 < umax := Real.log_pos ((one_lt_div hGb_pos).mpr hGb_lt_Gmax)
  have hpos := solutions_positive hb hc hd hα hγ hτ hsol
  obtain ⟨T0, hT0_pos, hbox⟩ := eventual_invariant_box ha hb hc hd he hα hγ hτ
    hImax hGmin_pos hGmin_box hImin_pos hImin_box hGmax_box hsol
  set u := fun s => Real.log (G s / Gb)
  set v := fun s => I s - Ib
  set u' := fun s => -phiFn b Gb (u s) - a * v s
  set T1 := T0 + τ + 1
  have hcont_u : ContinuousOn u (Set.Ici T0) := by
    have hG_cont : ContinuousOn (fun s => G s / Gb) (Set.Ici T0) :=
      (hsol.1.mono (fun s hs => by have : T0 ≤ s := hs; show -τ ≤ s; linarith)).div_const Gb
    exact hG_cont.log (fun s hs => ne_of_gt (div_pos (hpos s (by have : T0 ≤ s := hs; linarith)).1 hGb_pos))
  have hcont_v : ContinuousOn v (Set.Ici T0) :=
    (hsol.2.1.mono (fun s hs => by have : T0 ≤ s := hs; show -τ ≤ s; linarith)).sub continuousOn_const
  have hcont_u' : ContinuousOn u' (Set.Ici T0) := by
    unfold u' phiFn
    exact (continuousOn_const.mul
      (continuousOn_const.sub (Real.continuous_exp.comp_continuousOn hcont_u.neg))).neg.sub
      (continuousOn_const.mul hcont_v)
  set h := fun s => u s ^ 2 + v s ^ 2
  have hcont_h0 : ContinuousOn h (Set.Ici T0) := (hcont_u.pow 2).add (hcont_v.pow 2)
  have hcont_h : ContinuousOn h (Set.Ici T1) :=
    hcont_h0.mono (fun s hs => by have : T0 + τ + 1 ≤ s := hs; show T0 ≤ s; linarith)
  have hint_le : ∀ t : ℝ, T1 ≤ t →
      (∫ s in T1..t, h s) ≤ lkVal a d α γ τ Gb q R T0 u v u' T1 / η := by
    intro t ht
    let F : ℝ → ℝ := fun x =>
      lkVal a d α γ τ Gb q R T0 u v u' x + η * ((∫ s in T0..x, h s) - (∫ s in T0..T1, h s))
    have hanti : AntitoneOn F (Set.Icc T1 t) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc T1 t)
      · intro x hx
        have hbx := hbox x (by linarith [hx.1])
        obtain ⟨V', hVd, _⟩ := hV_dissip G I hsol T0 x hT0_pos (by linarith [hx.1]) hbx.1 hbx.2.1
        have hint_d : HasDerivAt (fun y => (∫ s in T0..y, h s) - (∫ s in T0..T1, h s)) (h x) x :=
          (integral_hasDerivAt_of_continuousOn_Ici hcont_h0 (by linarith [hx.1])).sub_const _
        exact (hVd.fun_add (hint_d.const_mul η)).continuousAt.continuousWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        have hbx := hbox x (by linarith [hx.1])
        obtain ⟨V', hVd, _⟩ := hV_dissip G I hsol T0 x hT0_pos (by linarith [hx.1]) hbx.1 hbx.2.1
        have hint_d : HasDerivAt (fun y => (∫ s in T0..y, h s) - (∫ s in T0..T1, h s)) (h x) x :=
          (integral_hasDerivAt_of_continuousOn_Ici hcont_h0 (by linarith [hx.1])).sub_const _
        exact (hVd.fun_add (hint_d.const_mul η)).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        have hbx := hbox x (by linarith [hx.1])
        obtain ⟨V', hVd, hle⟩ := hV_dissip G I hsol T0 x hT0_pos (by linarith [hx.1]) hbx.1 hbx.2.1
        have hint_d : HasDerivAt (fun y => (∫ s in T0..y, h s) - (∫ s in T0..T1, h s)) (h x) x :=
          (integral_hasDerivAt_of_continuousOn_Ici hcont_h0 (by linarith [hx.1])).sub_const _
        rw [(hVd.fun_add (hint_d.const_mul η)).deriv]
        linarith only [hle]
    have hFt := hanti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
    simp only [F, sub_self, mul_zero, add_zero] at hFt
    have hsplit : (∫ s in T0..t, h s) - (∫ s in T0..T1, h s) = ∫ s in T1..t, h s := by
      have hintA : IntervalIntegrable h MeasureTheory.volume T0 T1 :=
        (hcont_h0.mono (by intro s hs; rw [Set.uIcc_of_le (by linarith)] at hs; exact hs.1)).intervalIntegrable
      have hintB : IntervalIntegrable h MeasureTheory.volume T1 t :=
        (hcont_h0.mono (by intro s hs; rw [Set.uIcc_of_le ht] at hs; show T0 ≤ s; linarith [hs.1])).intervalIntegrable
      rw [← intervalIntegral.integral_add_adjacent_intervals hintA hintB, add_sub_cancel_left]
    rw [hsplit] at hFt
    have hbt := hbox t (by linarith)
    have hut_mem : umin ≤ u t ∧ u t ≤ umax :=
      ⟨Real.log_le_log (div_pos hGmin_pos hGb_pos) (div_le_div_of_nonneg_right hbt.1 (le_of_lt hGb_pos)),
       Real.log_le_log (div_pos (hpos t (by linarith)).1 hGb_pos) (div_le_div_of_nonneg_right hbt.2.1 (le_of_lt hGb_pos))⟩
    have hVt_nn : 0 ≤ lkVal a d α γ τ Gb q R T0 u v u' t := by
      have hco := lkVal_coercive (v := v) ha hd hα hγ hGb_pos hτ (le_of_lt hR_pos) hkpsi_lo_pos hcoerc
        (le_of_lt humin_neg) (le_of_lt humax_pos)
        hcont_u' (by linarith) hut_mem.1 hut_mem.2 hpsi_sec
      have : 0 ≤ (a * kpsi_lo - q ^ 2) / (2 * (a + kpsi_lo)) * (u t ^ 2 + v t ^ 2) :=
        mul_nonneg (le_of_lt hco.1) (add_nonneg (sq_nonneg _) (sq_nonneg _))
      linarith only [hco.2, this]
    exact (le_div_iff₀ hη_pos).mpr (by linarith only [hFt, hVt_nn])
  set M_u := max (-umin) umax + 1
  set M_v := max Imax Ib + 1
  set M_u' := b / Gmin + e + a * Imax + 1
  set M_v' := d + c * Imax + 1
  set K_lip := 2 * M_u * M_u' + 2 * M_v * M_v'
  have hK_lip_pos : 0 < K_lip := by
    have hImax_pos : 0 < Imax := lt_trans (div_pos hd hc) hImax
    have hMu : 0 < M_u := by linarith [le_max_right (-umin) umax]
    have hMv : 0 < M_v := by linarith [le_max_left Imax Ib]
    positivity
  have hlip_h : ∀ t1 t2 : ℝ, T1 ≤ t1 → T1 ≤ t2 → |h t1 - h t2| ≤ K_lip * |t1 - t2| := by
    have hderiv_h : ∀ s : ℝ, T1 ≤ s → ∃ h' : ℝ, HasDerivAt h h' s ∧ |h'| ≤ K_lip := by
      intro s hs
      have hbs := hbox s (by linarith)
      have hGs : 0 < G s := lt_of_lt_of_le hGmin_pos hbs.1
      have hdG := hsol.2.2.2.1 s (by linarith)
      have hdI := (obs_spec hsol (s := s) (by linarith)).2
      have hdu : HasDerivAt u ((b - e * G s - a * G s * I s) / G s) s := by
        have hd_div := hdG.div_const Gb
        exact (hd_div.log (ne_of_gt (div_pos hGs hGb_pos))).congr_deriv (by
          field_simp [ne_of_gt hGs, ne_of_gt hGb_pos])
      have hdv : HasDerivAt v (d * hill α γ (G (obs hsol s)) - c * I s) s := hdI.sub_const Ib
      have hdh : HasDerivAt h
          (2 * u s * ((b - e * G s - a * G s * I s) / G s) +
            2 * v s * (d * hill α γ (G (obs hsol s)) - c * I s)) s := by
        have h1 : HasDerivAt (fun x => u x ^ 2) (2 * u s * ((b - e * G s - a * G s * I s) / G s)) s :=
          ((hasDerivAt_pow 2 (u s)).comp s hdu).congr_deriv (by ring)
        have h2 : HasDerivAt (fun x => v x ^ 2) (2 * v s * (d * hill α γ (G (obs hsol s)) - c * I s)) s :=
          ((hasDerivAt_pow 2 (v s)).comp s hdv).congr_deriv (by ring)
        exact h1.fun_add h2
      refine ⟨_, hdh, ?_⟩
      have hus1 : umin ≤ u s := Real.log_le_log (div_pos hGmin_pos hGb_pos)
        (div_le_div_of_nonneg_right hbs.1 (le_of_lt hGb_pos))
      have hus2 : u s ≤ umax := Real.log_le_log (div_pos hGs hGb_pos)
        (div_le_div_of_nonneg_right hbs.2.1 (le_of_lt hGb_pos))
      have hu_abs : |u s| ≤ M_u := by
        rw [abs_le]
        exact ⟨by linarith [le_max_left (-umin) umax], by linarith [le_max_right (-umin) umax]⟩
      have hv_abs : |v s| ≤ M_v := by
        rw [abs_le]
        exact ⟨by linarith [hbs.2.2.1, le_max_right Imax Ib],
          by linarith [hbs.2.2.2, le_max_left Imax Ib]⟩
      have hu'_abs : |(b - e * G s - a * G s * I s) / G s| ≤ M_u' := by
        have heq : (b - e * G s - a * G s * I s) / G s = b / G s - e - a * I s := by
          field_simp [ne_of_gt hGs]
        rw [heq, abs_le]
        have h1 : b / G s ≤ b / Gmin := div_le_div_of_nonneg_left (le_of_lt hb) hGmin_pos hbs.1
        have h2 : 0 < b / G s := div_pos hb hGs
        have h3 : 0 < I s := lt_of_lt_of_le hImin_pos hbs.2.2.1
        have h4 : a * I s ≤ a * Imax := mul_le_mul_of_nonneg_left hbs.2.2.2 (le_of_lt ha)
        have h5 : 0 < a * I s := mul_pos ha h3
        exact ⟨by linarith, by linarith⟩
      have hv'_abs : |d * hill α γ (G (obs hsol s)) - c * I s| ≤ M_v' := by
        rw [abs_le]
        have hh0 : 0 ≤ d * hill α γ (G (obs hsol s)) := mul_nonneg (le_of_lt hd) (hill_nonneg hα hγ)
        have hh1 : d * hill α γ (G (obs hsol s)) ≤ d := by
          have := mul_le_mul_of_nonneg_left (le_of_lt (hill_lt_one (x := G (obs hsol s)) hα hγ)) (le_of_lt hd)
          linarith
        have h3 : 0 < c * I s := mul_pos hc (lt_of_lt_of_le hImin_pos hbs.2.2.1)
        have h4 : c * I s ≤ c * Imax := mul_le_mul_of_nonneg_left hbs.2.2.2 (le_of_lt hc)
        exact ⟨by linarith, by linarith⟩
      have htri := abs_add_le
        (2 * u s * ((b - e * G s - a * G s * I s) / G s))
        (2 * v s * (d * hill α γ (G (obs hsol s)) - c * I s))
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
      have hMu_nn : 0 ≤ M_u := by linarith [le_max_right (-umin) umax]
      have hMv_nn : 0 ≤ M_v := by linarith [le_max_left Imax Ib, lt_trans (div_pos hd hc) hImax]
      have hp1 : 2 * |u s| * |(b - e * G s - a * G s * I s) / G s| ≤ 2 * M_u * M_u' := by
        have := mul_le_mul hu_abs hu'_abs (abs_nonneg _) hMu_nn
        linarith
      have hp2 : 2 * |v s| * |d * hill α γ (G (obs hsol s)) - c * I s| ≤ 2 * M_v * M_v' := by
        have := mul_le_mul hv_abs hv'_abs (abs_nonneg _) hMv_nn
        linarith
      linarith only [htri, hp1, hp2]
    intro t1 t2 ht1 ht2
    by_cases heq : t1 = t2
    · subst heq; simp
    · have hpair : ∀ x y : ℝ, T1 ≤ x → x < y → |h y - h x| ≤ K_lip * (y - x) := by
        intro x y hx hxy
        have hcont_xy : ContinuousOn h (Set.Icc x y) :=
          hcont_h.mono (fun s hs => le_trans hx hs.1)
        have hdiff_xy : ∀ s ∈ Set.Ioo x y, HasDerivAt h (deriv h s) s := by
          intro s hs
          obtain ⟨h', hh', _⟩ := hderiv_h s (le_trans hx (le_of_lt hs.1))
          rwa [hh'.deriv]
        obtain ⟨c0, hc0, hslope⟩ := exists_hasDerivAt_eq_slope h (deriv h) hxy hcont_xy hdiff_xy
        obtain ⟨h', hh', hbd⟩ := hderiv_h c0 (le_trans hx (le_of_lt hc0.1))
        rw [hh'.deriv] at hslope
        have hsub : h y - h x = h' * (y - x) := by
          rw [hslope, div_mul_cancel₀ _ (ne_of_gt (sub_pos.mpr hxy))]
        rw [hsub, abs_mul, abs_of_pos (sub_pos.mpr hxy)]
        exact mul_le_mul_of_nonneg_right hbd (le_of_lt (sub_pos.mpr hxy))
      rcases lt_or_gt_of_ne heq with hlt | hgt
      · rw [abs_sub_comm, abs_sub_comm t1 t2, abs_of_pos (sub_pos.mpr hlt)]
        exact hpair t1 t2 ht1 hlt
      · rw [abs_of_pos (sub_pos.mpr hgt)]
        exact hpair t2 t1 ht2 hgt
  have hh_tendsto : Filter.Tendsto h Filter.atTop (nhds 0) :=
    barbalat_lipschitz hK_lip_pos (fun t _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) hlip_h hint_le
  have hu_tendsto : Filter.Tendsto u Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop] at hh_tendsto ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hh_tendsto (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨N, fun t ht => ?_⟩
    have h1 := hN t ht
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))] at h1
    rw [Real.dist_eq, sub_zero]
    exact abs_lt_of_sq_lt_sq (by linarith only [h1, sq_nonneg (v t)]) (le_of_lt hε)
  have hv_tendsto : Filter.Tendsto v Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop] at hh_tendsto ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hh_tendsto (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨N, fun t ht => ?_⟩
    have h1 := hN t ht
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))] at h1
    rw [Real.dist_eq, sub_zero]
    exact abs_lt_of_sq_lt_sq (by linarith only [h1, sq_nonneg (u t)]) (le_of_lt hε)
  constructor
  · have hG_ev : (fun t => Gb * Real.exp (u t)) =ᶠ[Filter.atTop] G := by
      filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
      simp only [u, Real.exp_log (div_pos (hpos t ht).1 hGb_pos)]
      exact mul_div_cancel₀ _ (ne_of_gt hGb_pos)
    have hlim : Filter.Tendsto (fun t => Gb * Real.exp (u t)) Filter.atTop (nhds Gb) := by
      have h1 := (Real.continuous_exp.tendsto 0).comp hu_tendsto
      simpa [Real.exp_zero] using h1.const_mul Gb
    exact hlim.congr' hG_ev
  · have hI_eq : I = fun t => v t + Ib := by funext t; simp [v]
    rw [hI_eq]
    simpa using hv_tendsto.add_const Ib

theorem gas_of_lk_certificate
    (a b c d e α γ τ : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e)
    (hα : 0 < α) (hγ : 0 < γ) (hτ : 0 < τ)
    (Gb_lo Gb_hi Imax Gmin Imin Gmax kphi_lo kphi_hi kpsi_lo q S η : ℝ)
    (hGmin_pos : 0 < Gmin) (hGmin_lt : Gmin < Gb_lo) (hGb_lt : Gb_lo < Gb_hi)
    (hGb_lt_α : Gb_hi < α) (hα_lt_Gmax : α < Gmax)
    (hHlo : equilFn a c d e α γ Gb_lo < b) (hHhi : b < equilFn a c d e α γ Gb_hi)
    (hImax : d / c < Imax) (hGmin_box : Gmin < b / (e + a * Imax))
    (hImin_pos : 0 < Imin) (hImin_box : Imin < (d / c) * hill α γ Gmin)
    (hGmax_box : b / (e + a * Imin) < Gmax)
    (hkphi_lo_pos : 0 < kphi_lo) (hkpsi_lo_pos : 0 < kpsi_lo)
    (hq_pos : 0 < q) (hS_pos : 0 < S) (hη_pos : 0 < η)
    (hcoerc : q ^ 2 < a * kpsi_lo)
    (hsec_phi_lo : ∀ Gb : ℝ, Gb_lo < Gb → Gb < Gb_hi →
      kphi_lo ≤ (b / Gb) * ((1 - Real.exp (-Real.log (Gmax / Gb))) / Real.log (Gmax / Gb)))
    (hsec_phi_hi : ∀ Gb : ℝ, Gb_lo < Gb → Gb < Gb_hi →
      (b / Gb) * ((1 - Real.exp (-Real.log (Gmin / Gb))) / Real.log (Gmin / Gb)) ≤ kphi_hi)
    (hsec_psi_min : ∀ Gb : ℝ, Gb_lo < Gb → Gb < Gb_hi →
      kpsi_lo ≤ psiFn d α γ Gb (Real.log (Gmin / Gb)) / Real.log (Gmin / Gb))
    (hsec_psi_max : ∀ Gb : ℝ, Gb_lo < Gb → Gb < Gb_hi →
      kpsi_lo ≤ psiFn d α γ Gb (Real.log (Gmax / Gb)) / Real.log (Gmax / Gb))
    (hD_pos : 0 < a * (c - q) - S * a ^ 2 - ((d * γ / 4) ^ 2 * τ ^ 2 / (4 * S)) * a ^ 2 - η)
    (hA_lo : 0 < kpsi_lo * (kphi_lo + q) - S * kphi_lo ^ 2 -
      ((d * γ / 4) ^ 2 * τ ^ 2 / (4 * S)) * q ^ 2 - η)
    (hA_hi : 0 < kpsi_lo * (kphi_hi + q) - S * kphi_hi ^ 2 -
      ((d * γ / 4) ^ 2 * τ ^ 2 / (4 * S)) * q ^ 2 - η)
    (hdet_lo : 0 < (kpsi_lo * (kphi_lo + q) - S * kphi_lo ^ 2 -
        ((d * γ / 4) ^ 2 * τ ^ 2 / (4 * S)) * q ^ 2 - η) *
        (a * (c - q) - S * a ^ 2 - ((d * γ / 4) ^ 2 * τ ^ 2 / (4 * S)) * a ^ 2 - η) -
        (-(1 / 2 : ℝ) * q * (kphi_lo + c) - S * a * kphi_lo +
          ((d * γ / 4) ^ 2 * τ ^ 2 / (4 * S)) * q * a) ^ 2)
    (hdet_hi : 0 < (kpsi_lo * (kphi_hi + q) - S * kphi_hi ^ 2 -
        ((d * γ / 4) ^ 2 * τ ^ 2 / (4 * S)) * q ^ 2 - η) *
        (a * (c - q) - S * a ^ 2 - ((d * γ / 4) ^ 2 * τ ^ 2 / (4 * S)) * a ^ 2 - η) -
        (-(1 / 2 : ℝ) * q * (kphi_hi + c) - S * a * kphi_hi +
          ((d * γ / 4) ^ 2 * τ ^ 2 / (4 * S)) * q * a) ^ 2) :
    WindowGAS a b c d e α γ τ := by
  refine ⟨equilibrium_unique a b c d e α γ ha hb hc hd he hα hγ, ?_⟩
  rintro ⟨Gb, Ib⟩ hEq
  have hGb_pos : 0 < Gb := hEq.1
  obtain ⟨hGb_gt_lo, hGb_lt_hi⟩ := equilibrium_bracket ha hc hd he hα hγ hEq
    (by linarith) (by linarith) hHlo hHhi
  have hGb_lt_α' : Gb < α := lt_trans hGb_lt_hi hGb_lt_α
  have hGmin_lt_Gb : Gmin < Gb := lt_trans hGmin_lt hGb_gt_lo
  have hGb_lt_Gmax : Gb < Gmax := lt_trans hGb_lt_α' hα_lt_Gmax
  set umin := Real.log (Gmin / Gb)
  set umax := Real.log (Gmax / Gb)
  have humin_neg : umin < 0 := Real.log_neg (div_pos hGmin_pos hGb_pos) ((div_lt_one hGb_pos).mpr hGmin_lt_Gb)
  have humax_gt_u0 : Real.log (α / Gb) < umax :=
    Real.log_lt_log (div_pos hα hGb_pos) (div_lt_div_of_pos_right hα_lt_Gmax hGb_pos)
  have humax_pos : 0 < umax :=
    lt_trans (Real.log_pos ((one_lt_div hGb_pos).mpr hGb_lt_α')) humax_gt_u0
  have hphi_sec : ∀ s : ℝ, umin ≤ s → s ≤ umax → s ≠ 0 →
      kphi_lo ≤ phiFn b Gb s / s ∧ phiFn b Gb s / s ≤ kphi_hi := by
    intro s hs1 hs2 hs0
    have h := phiFn_secant_bounds hb hGb_pos humin_neg humax_pos hs1 hs2 hs0
    exact ⟨le_trans (hsec_phi_lo Gb hGb_gt_lo hGb_lt_hi) h.1,
      le_trans h.2 (hsec_phi_hi Gb hGb_gt_lo hGb_lt_hi)⟩
  have hpsi_sec : ∀ s : ℝ, umin ≤ s → s ≤ umax → s ≠ 0 → kpsi_lo ≤ psiFn d α γ Gb s / s :=
    fun s hs1 hs2 hs0 => psiFn_secant_lower hd hα hγ hGb_pos hGb_lt_α' humin_neg humax_gt_u0
      hs1 hs2 hs0 (hsec_psi_min Gb hGb_gt_lo hGb_lt_hi) (hsec_psi_max Gb hGb_gt_lo hGb_lt_hi)
  have hV_dissip := fun (G I : ℝ → ℝ) (hsol : WindowSolution a b c d e α γ τ G I)
      (tbase t : ℝ) (htbase : 0 < tbase) (ht : tbase + τ < t) (hG1 : Gmin ≤ G t) (hG2 : G t ≤ Gmax) =>
    lk_dissipation_of_box hb hc hd hα hγ hτ hEq hGmin_pos hkphi_lo_pos hq_pos hS_pos
      hphi_sec hpsi_sec hD_pos hA_lo hA_hi hdet_lo hdet_hi hsol htbase ht hG1 hG2
  exact ⟨lyapunov_stability_of_lk ha hb hc hd he hα hγ hτ hEq hGmin_pos hGmin_lt_Gb hGb_lt_Gmax
      hkpsi_lo_pos hq_pos (div_pos hS_pos hτ) hη_pos hcoerc hpsi_sec hV_dissip,
    global_attractivity_of_lk ha hb hc hd he hα hγ hτ hEq hImax hGmin_pos hGmin_lt_Gb hGb_lt_Gmax
      hGmin_box hImin_pos hImin_box hGmax_box hkpsi_lo_pos (div_pos hS_pos hτ) hη_pos hcoerc
      hpsi_sec hV_dissip⟩

/-! ### Section 8: Exact rational certificates for Subject 7 and Subject 27 -/

lemma hill_ratio_le {α γ x U : ℝ} (hα : 0 < α) (hx : 0 < x) (hU : (x / α) ^ γ ≤ U) :
    hill α γ x ≤ U / (1 + U) := by
  rw [hill_eq_ratio hα hx]
  exact frac_mono_of_le (le_of_lt (Real.rpow_pos_of_pos (div_pos hx hα) γ)) hU

lemma hill_ratio_ge {α γ x L : ℝ} (hα : 0 < α) (hx : 0 < x) (hL0 : 0 ≤ L) (hL : L ≤ (x / α) ^ γ) :
    L / (1 + L) ≤ hill α γ x := by
  rw [hill_eq_ratio hα hx]
  exact frac_mono_of_le hL0 hL

lemma secant_phi_lo_of_bounds {b Gb Gb_lo Gb_hi Gmax umax_hi kphi_lo : ℝ}
    (hb : 0 < b) (hGb_lo : 0 < Gb_lo) (h1 : Gb_lo < Gb) (h2 : Gb < Gb_hi)
    (hGmax : Gb_hi < Gmax) (humax : Real.log (Gmax / Gb_lo) ≤ umax_hi) (humax_pos : 0 < umax_hi)
    (hnum : kphi_lo ≤ (b / Gb_hi) * (1 - Gb_hi / Gmax) / umax_hi) :
    kphi_lo ≤ (b / Gb) * ((1 - Real.exp (-Real.log (Gmax / Gb))) / Real.log (Gmax / Gb)) := by
  have hGb : 0 < Gb := lt_trans hGb_lo h1
  have hGmax_pos : 0 < Gmax := lt_trans (lt_trans hGb h2) hGmax
  have hlog_pos : 0 < Real.log (Gmax / Gb) := Real.log_pos ((one_lt_div hGb).mpr (lt_trans h2 hGmax))
  have hlog_le : Real.log (Gmax / Gb) ≤ umax_hi :=
    le_trans (Real.log_le_log (div_pos hGmax_pos hGb)
      (div_le_div_of_nonneg_left (le_of_lt hGmax_pos) hGb_lo (le_of_lt h1))) humax
  have hexp : Real.exp (-Real.log (Gmax / Gb)) = Gb / Gmax := by
    rw [Real.exp_neg, Real.exp_log (div_pos hGmax_pos hGb), inv_div]
  rw [hexp]
  have h1m : 1 - Gb_hi / Gmax ≤ 1 - Gb / Gmax := by
    have := div_le_div_of_nonneg_right (le_of_lt h2) (le_of_lt hGmax_pos); linarith
  have h1m_nn : 0 ≤ 1 - Gb_hi / Gmax := by
    have : Gb_hi / Gmax < 1 := (div_lt_one hGmax_pos).mpr hGmax; linarith
  have hb_le : b / Gb_hi ≤ b / Gb :=
    div_le_div_of_nonneg_left (le_of_lt hb) hGb (le_of_lt h2)
  have hfrac : (1 - Gb_hi / Gmax) / umax_hi ≤ (1 - Gb / Gmax) / Real.log (Gmax / Gb) :=
    div_le_div₀ (by linarith) h1m hlog_pos hlog_le
  have hprod : (b / Gb_hi) * ((1 - Gb_hi / Gmax) / umax_hi) ≤
      (b / Gb) * ((1 - Gb / Gmax) / Real.log (Gmax / Gb)) :=
    mul_le_mul hb_le hfrac (div_nonneg h1m_nn (le_of_lt humax_pos)) (le_of_lt (div_pos hb hGb))
  linarith [mul_div_assoc (b / Gb_hi) (1 - Gb_hi / Gmax) umax_hi]

lemma secant_phi_hi_of_bounds {b Gb Gb_lo Gb_hi Gmin abs_umin_lo kphi_hi : ℝ}
    (hb : 0 < b) (hGmin : 0 < Gmin) (hGmin_lt : Gmin < Gb_lo) (h1 : Gb_lo < Gb) (h2 : Gb < Gb_hi)
    (humin : abs_umin_lo ≤ Real.log (Gb_lo / Gmin)) (humin_pos : 0 < abs_umin_lo)
    (hnum : (b / Gb_lo) * (Gb_hi / Gmin - 1) / abs_umin_lo ≤ kphi_hi) :
    (b / Gb) * ((1 - Real.exp (-Real.log (Gmin / Gb))) / Real.log (Gmin / Gb)) ≤ kphi_hi := by
  have hGb_lo : 0 < Gb_lo := lt_trans hGmin hGmin_lt
  have hGb : 0 < Gb := lt_trans hGb_lo h1
  have hlog_neg : Real.log (Gmin / Gb) = -Real.log (Gb / Gmin) := by
    rw [← Real.log_inv, inv_div]
  have hexp : Real.exp (-Real.log (Gmin / Gb)) = Gb / Gmin := by
    rw [Real.exp_neg, Real.exp_log (div_pos hGmin hGb), inv_div]
  rw [hexp, hlog_neg]
  have hEq : (1 - Gb / Gmin) / (-Real.log (Gb / Gmin)) = (Gb / Gmin - 1) / Real.log (Gb / Gmin) := by
    ring
  rw [hEq]
  have hlog_ge : abs_umin_lo ≤ Real.log (Gb / Gmin) :=
    le_trans humin (Real.log_le_log (div_pos hGb_lo hGmin)
      (div_le_div_of_nonneg_right (le_of_lt h1) (le_of_lt hGmin)))
  have hnum_le : Gb / Gmin - 1 ≤ Gb_hi / Gmin - 1 := by
    have := div_le_div_of_nonneg_right (le_of_lt h2) (le_of_lt hGmin); linarith
  have hnum_nn : 0 ≤ Gb / Gmin - 1 := by
    have : 1 < Gb / Gmin := (one_lt_div hGmin).mpr (lt_trans hGmin_lt h1); linarith
  have hb_le : b / Gb ≤ b / Gb_lo :=
    div_le_div_of_nonneg_left (le_of_lt hb) hGb_lo (le_of_lt h1)
  have hfrac : (Gb / Gmin - 1) / Real.log (Gb / Gmin) ≤ (Gb_hi / Gmin - 1) / abs_umin_lo :=
    div_le_div₀ (by linarith) hnum_le humin_pos hlog_ge
  have hprod : (b / Gb) * ((Gb / Gmin - 1) / Real.log (Gb / Gmin)) ≤
      (b / Gb_lo) * ((Gb_hi / Gmin - 1) / abs_umin_lo) :=
    mul_le_mul hb_le hfrac (div_nonneg hnum_nn (lt_of_lt_of_le humin_pos hlog_ge).le) (le_of_lt (div_pos hb hGb_lo))
  linarith [mul_div_assoc (b / Gb_lo) (Gb_hi / Gmin - 1) abs_umin_lo]

lemma secant_psi_min_of_bounds {d α γ Gb Gb_lo Gb_hi Gmin f_Gblo_lo f_Gmin_hi abs_umin_hi kpsi_lo : ℝ}
    (hd : 0 < d) (hα : 0 < α) (hγ : 0 < γ) (hGmin : 0 < Gmin) (hGmin_lt : Gmin < Gb_lo)
    (h1 : Gb_lo < Gb) (h2 : Gb < Gb_hi)
    (hf1 : f_Gblo_lo ≤ hill α γ Gb_lo) (hf2 : hill α γ Gmin ≤ f_Gmin_hi)
    (hdiff_nn : 0 ≤ f_Gblo_lo - f_Gmin_hi)
    (hlog : Real.log (Gb_hi / Gmin) ≤ abs_umin_hi)
    (hnum : kpsi_lo ≤ d * (f_Gblo_lo - f_Gmin_hi) / abs_umin_hi) :
    kpsi_lo ≤ psiFn d α γ Gb (Real.log (Gmin / Gb)) / Real.log (Gmin / Gb) := by
  have hGb_lo : 0 < Gb_lo := lt_trans hGmin hGmin_lt
  have hGb : 0 < Gb := lt_trans hGb_lo h1
  have hGb_hi : 0 < Gb_hi := lt_trans hGb h2
  have hexp : Gb * Real.exp (Real.log (Gmin / Gb)) = Gmin := by
    rw [Real.exp_log (div_pos hGmin hGb)]; exact mul_div_cancel₀ _ (ne_of_gt hGb)
  have hlog_neg : Real.log (Gmin / Gb) = -Real.log (Gb / Gmin) := by
    rw [← Real.log_inv, inv_div]
  simp only [psiFn, hLog, hexp]
  rw [hlog_neg]
  have hEq : d * (hill α γ Gmin - hill α γ Gb) / (-Real.log (Gb / Gmin)) =
      d * (hill α γ Gb - hill α γ Gmin) / Real.log (Gb / Gmin) := by ring
  rw [hEq]
  have hlog_pos : 0 < Real.log (Gb / Gmin) := Real.log_pos ((one_lt_div hGmin).mpr (lt_trans hGmin_lt h1))
  have hlog_le : Real.log (Gb / Gmin) ≤ abs_umin_hi :=
    le_trans (Real.log_le_log (div_pos hGb hGmin)
      (div_le_div_of_nonneg_right (le_of_lt h2) (le_of_lt hGmin))) hlog
  have hf_ge : f_Gblo_lo ≤ hill α γ Gb := le_trans hf1 (hill_mono hα hγ (le_of_lt hGb_lo) (le_of_lt h1))
  have hnum_ge : d * (f_Gblo_lo - f_Gmin_hi) ≤ d * (hill α γ Gb - hill α γ Gmin) :=
    mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hd)
  have hfrac : d * (f_Gblo_lo - f_Gmin_hi) / abs_umin_hi ≤
      d * (hill α γ Gb - hill α γ Gmin) / Real.log (Gb / Gmin) :=
    div_le_div₀ (by nlinarith) hnum_ge hlog_pos hlog_le
  linarith

lemma secant_psi_max_of_bounds {d α γ Gb Gb_lo Gb_hi Gmax f_Gmax_lo f_Gbhi_hi umax_hi kpsi_lo : ℝ}
    (hd : 0 < d) (hα : 0 < α) (hγ : 0 < γ) (hGb_lo : 0 < Gb_lo) (h1 : Gb_lo < Gb) (h2 : Gb < Gb_hi)
    (hGmax : Gb_hi < Gmax)
    (hf1 : f_Gmax_lo ≤ hill α γ Gmax) (hf2 : hill α γ Gb_hi ≤ f_Gbhi_hi)
    (hdiff_nn : 0 ≤ f_Gmax_lo - f_Gbhi_hi)
    (hlog : Real.log (Gmax / Gb_lo) ≤ umax_hi)
    (hnum : kpsi_lo ≤ d * (f_Gmax_lo - f_Gbhi_hi) / umax_hi) :
    kpsi_lo ≤ psiFn d α γ Gb (Real.log (Gmax / Gb)) / Real.log (Gmax / Gb) := by
  have hGb : 0 < Gb := lt_trans hGb_lo h1
  have hGmax_pos : 0 < Gmax := lt_trans (lt_trans hGb h2) hGmax
  have hexp : Gb * Real.exp (Real.log (Gmax / Gb)) = Gmax := by
    rw [Real.exp_log (div_pos hGmax_pos hGb)]; exact mul_div_cancel₀ _ (ne_of_gt hGb)
  simp only [psiFn, hLog, hexp]
  have hlog_pos : 0 < Real.log (Gmax / Gb) := Real.log_pos ((one_lt_div hGb).mpr (lt_trans h2 hGmax))
  have hlog_le : Real.log (Gmax / Gb) ≤ umax_hi :=
    le_trans (Real.log_le_log (div_pos hGmax_pos hGb)
      (div_le_div_of_nonneg_left (le_of_lt hGmax_pos) hGb_lo (le_of_lt h1))) hlog
  have hf_le : hill α γ Gb ≤ f_Gbhi_hi := le_trans (hill_mono hα hγ (le_of_lt hGb) (le_of_lt h2)) hf2
  have hnum_ge : d * (f_Gmax_lo - f_Gbhi_hi) ≤ d * (hill α γ Gmax - hill α γ Gb) :=
    mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hd)
  have hfrac : d * (f_Gmax_lo - f_Gbhi_hi) / umax_hi ≤
      d * (hill α γ Gmax - hill α γ Gb) / Real.log (Gmax / Gb) :=
    div_le_div₀ (by nlinarith) hnum_ge hlog_pos hlog_le
  linarith

theorem gas_subject7 :
    WindowGAS
      (369212 / 1000000000 : ℝ) (124217 / 100000 : ℝ) (18146 / 100000 : ℝ)
      (189992 / 10000 : ℝ) (10081 / 10000000000 : ℝ) (102628 / 1000 : ℝ)
      (331137 / 100000 : ℝ) (101688 / 10000 : ℝ) := by
  -- Exact rpow witnesses using tiny bases and `13/4 ≤ 331137/100000 ≤ 10/3`
  have hr_Gblo_hi : ((86 : ℝ) / (102628 / 1000)) ^ (331137 / 100000 : ℝ) ≤ (57 / 100 : ℝ) := by
    have h1 : ((86 : ℝ) / (102628 / 1000)) ^ (331137 / 100000 : ℝ) ≤
        ((86 : ℝ) / (102628 / 1000)) ^ ((13 : ℝ) / (4 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
    have h2 : ((86 : ℝ) / (102628 / 1000)) ^ ((13 : ℝ) / (4 : ℝ)) ≤
        ((838 / 1000 : ℝ)) ^ ((13 : ℝ) / (4 : ℝ)) :=
      Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
    exact le_trans (le_trans h1 h2)
      (rpow_le_of_pow_le (m := 13) (n := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hr_Gblo_lo : (55 / 100 : ℝ) ≤ ((86 : ℝ) / (102628 / 1000)) ^ (331137 / 100000 : ℝ) := by
    have h1 : ((837 / 1000 : ℝ)) ^ ((10 : ℝ) / (3 : ℝ)) ≤
        ((86 : ℝ) / (102628 / 1000)) ^ ((10 : ℝ) / (3 : ℝ)) :=
      Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
    have h2 : ((86 : ℝ) / (102628 / 1000)) ^ ((10 : ℝ) / (3 : ℝ)) ≤
        ((86 : ℝ) / (102628 / 1000)) ^ (331137 / 100000 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
    exact le_trans (le_rpow_of_le_pow (m := 10) (n := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (le_trans h1 h2)
  have hr_Gbhi_lo : (62 / 100 : ℝ) ≤ ((89 : ℝ) / (102628 / 1000)) ^ (331137 / 100000 : ℝ) := by
    have h1 : ((867 / 1000 : ℝ)) ^ ((10 : ℝ) / (3 : ℝ)) ≤
        ((89 : ℝ) / (102628 / 1000)) ^ ((10 : ℝ) / (3 : ℝ)) :=
      Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
    have h2 : ((89 : ℝ) / (102628 / 1000)) ^ ((10 : ℝ) / (3 : ℝ)) ≤
        ((89 : ℝ) / (102628 / 1000)) ^ (331137 / 100000 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
    exact le_trans (le_rpow_of_le_pow (m := 10) (n := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (le_trans h1 h2)
  have hr_Gbhi_hi : ((89 : ℝ) / (102628 / 1000)) ^ (331137 / 100000 : ℝ) ≤ (64 / 100 : ℝ) := by
    have h1 : ((89 : ℝ) / (102628 / 1000)) ^ (331137 / 100000 : ℝ) ≤
        ((89 : ℝ) / (102628 / 1000)) ^ ((13 : ℝ) / (4 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
    have h2 : ((89 : ℝ) / (102628 / 1000)) ^ ((13 : ℝ) / (4 : ℝ)) ≤
        ((868 / 1000 : ℝ)) ^ ((13 : ℝ) / (4 : ℝ)) :=
      Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
    exact le_trans (le_trans h1 h2)
      (rpow_le_of_pow_le (m := 13) (n := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hr_Gmin_lo : (18 / 1000 : ℝ) ≤ ((31 : ℝ) / (102628 / 1000)) ^ (331137 / 100000 : ℝ) := by
    have h1 : ((302 / 1000 : ℝ)) ^ ((10 : ℝ) / (3 : ℝ)) ≤
        ((31 : ℝ) / (102628 / 1000)) ^ ((10 : ℝ) / (3 : ℝ)) :=
      Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
    have h2 : ((31 : ℝ) / (102628 / 1000)) ^ ((10 : ℝ) / (3 : ℝ)) ≤
        ((31 : ℝ) / (102628 / 1000)) ^ (331137 / 100000 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
    exact le_trans (le_rpow_of_le_pow (m := 10) (n := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (le_trans h1 h2)
  have hr_Gmin_hi : ((31 : ℝ) / (102628 / 1000)) ^ (331137 / 100000 : ℝ) ≤ (21 / 1000 : ℝ) := by
    have h1 : ((31 : ℝ) / (102628 / 1000)) ^ (331137 / 100000 : ℝ) ≤
        ((31 : ℝ) / (102628 / 1000)) ^ ((13 : ℝ) / (4 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
    have h2 : ((31 : ℝ) / (102628 / 1000)) ^ ((13 : ℝ) / (4 : ℝ)) ≤
        ((303 / 1000 : ℝ)) ^ ((13 : ℝ) / (4 : ℝ)) :=
      Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
    exact le_trans (le_trans h1 h2)
      (rpow_le_of_pow_le (m := 13) (n := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hr_Gmax_lo : (10000 : ℝ) ≤ ((1900 : ℝ) / (102628 / 1000)) ^ (331137 / 100000 : ℝ) := by
    have h1 : (18 : ℝ) ^ ((13 : ℝ) / (4 : ℝ)) ≤
        ((1900 : ℝ) / (102628 / 1000)) ^ ((13 : ℝ) / (4 : ℝ)) :=
      Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
    have h2 : ((1900 : ℝ) / (102628 / 1000)) ^ ((13 : ℝ) / (4 : ℝ)) ≤
        ((1900 : ℝ) / (102628 / 1000)) ^ (331137 / 100000 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    exact le_trans (le_rpow_of_le_pow (m := 13) (n := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (le_trans h1 h2)
  -- Hill bounds
  have hf_Gblo_hi := hill_ratio_le (by norm_num) (by norm_num) hr_Gblo_hi
  have hf_Gblo_lo := hill_ratio_ge (by norm_num) (by norm_num) (by norm_num) hr_Gblo_lo
  have hf_Gbhi_lo := hill_ratio_ge (by norm_num) (by norm_num) (by norm_num) hr_Gbhi_lo
  have hf_Gbhi_hi := hill_ratio_le (by norm_num) (by norm_num) hr_Gbhi_hi
  have hf_Gmin_lo := hill_ratio_ge (by norm_num) (by norm_num) (by norm_num) hr_Gmin_lo
  have hf_Gmin_hi := hill_ratio_le (by norm_num) (by norm_num) hr_Gmin_hi
  have hf_Gmax_lo := hill_ratio_ge (by norm_num) (by norm_num) (by norm_num) hr_Gmax_lo
  -- Dyadic log bounds
  have hlog_umin_lo : (102 / 100 : ℝ) ≤ Real.log ((86 : ℝ) / 31) :=
    log_ge_of_dyadic (k := 1) (z := 6 / 37) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hlog_umin_hi : Real.log ((89 : ℝ) / 31) ≤ (106 / 100 : ℝ) :=
    log_le_of_dyadic (k := 1) (z := 27 / 151) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hlog_umax_hi : Real.log ((1900 : ℝ) / 86) ≤ (310 / 100 : ℝ) :=
    log_le_of_dyadic (k := 4) (z := 131 / 819) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact gas_of_lk_certificate
    (369212 / 1000000000) (124217 / 100000) (18146 / 100000)
    (189992 / 10000) (10081 / 10000000000) (102628 / 1000)
    (331137 / 100000) (101688 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    86 89 106 31 (18 / 10) 1900 (42 / 10000) (27 / 1000) (37 / 10)
    (8 / 1000) 80 (1 / 1000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by unfold equilFn; linarith only [hf_Gblo_hi])
    (by unfold equilFn; linarith only [hf_Gbhi_lo])
    (by norm_num) (by norm_num) (by norm_num) (by linarith only [hf_Gmin_lo]) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun Gb h1 h2 => secant_phi_lo_of_bounds (by norm_num) (by norm_num) h1 h2 (by norm_num)
      hlog_umax_hi (by norm_num) (by norm_num))
    (fun Gb h1 h2 => secant_phi_hi_of_bounds (by norm_num) (by norm_num) (by norm_num) h1 h2
      hlog_umin_lo (by norm_num) (by norm_num))
    (fun Gb h1 h2 => secant_psi_min_of_bounds (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) h1 h2 hf_Gblo_lo hf_Gmin_hi (by norm_num) hlog_umin_hi (by norm_num))
    (fun Gb h1 h2 => secant_psi_max_of_bounds (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) h1 h2 (by norm_num) hf_Gmax_lo hf_Gbhi_hi (by norm_num) hlog_umax_hi (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem gas_subject27 :
    WindowGAS
      (637576 / 10000000000 : ℝ) (246901 / 1000000 : ℝ) (9 / 100 : ℝ)
      (323333 / 10000 : ℝ) (1 / 20000 : ℝ) (160 : ℝ)
      (16 / 5 : ℝ) (85 / 4 : ℝ) := by
  have hr_Gblo_hi : ((86 : ℝ) / 160) ^ ((16 : ℝ) / (5 : ℝ)) ≤ (138 / 1000 : ℝ) :=
    rpow_le_of_pow_le (m := 16) (n := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hr_Gblo_lo : (136 / 1000 : ℝ) ≤ ((86 : ℝ) / 160) ^ ((16 : ℝ) / (5 : ℝ)) :=
    le_rpow_of_le_pow (m := 16) (n := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hr_Gbhi_lo : (142 / 1000 : ℝ) ≤ ((87 : ℝ) / 160) ^ ((16 : ℝ) / (5 : ℝ)) :=
    le_rpow_of_le_pow (m := 16) (n := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hr_Gbhi_hi : ((87 : ℝ) / 160) ^ ((16 : ℝ) / (5 : ℝ)) ≤ (144 / 1000 : ℝ) :=
    rpow_le_of_pow_le (m := 16) (n := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hr_Gmin_lo : (17 / 100000 : ℝ) ≤ ((107 / 10 : ℝ) / 160) ^ ((16 : ℝ) / (5 : ℝ)) :=
    le_rpow_of_le_pow (m := 16) (n := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hr_Gmin_hi : ((107 / 10 : ℝ) / 160) ^ ((16 : ℝ) / (5 : ℝ)) ≤ (18 / 100000 : ℝ) :=
    rpow_le_of_pow_le (m := 16) (n := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hr_Gmax_lo : (40000 : ℝ) ≤ ((4700 : ℝ) / 160) ^ ((16 : ℝ) / (5 : ℝ)) := by
    have h1 : (29 : ℝ) ^ ((16 : ℝ) / (5 : ℝ)) ≤ ((4700 : ℝ) / 160) ^ ((16 : ℝ) / (5 : ℝ)) :=
      Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
    exact le_trans (le_rpow_of_le_pow (m := 16) (n := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) h1
  have hf_Gblo_hi := hill_ratio_le (by norm_num) (by norm_num) hr_Gblo_hi
  have hf_Gblo_lo := hill_ratio_ge (by norm_num) (by norm_num) (by norm_num) hr_Gblo_lo
  have hf_Gbhi_lo := hill_ratio_ge (by norm_num) (by norm_num) (by norm_num) hr_Gbhi_lo
  have hf_Gbhi_hi := hill_ratio_le (by norm_num) (by norm_num) hr_Gbhi_hi
  have hf_Gmin_lo := hill_ratio_ge (by norm_num) (by norm_num) (by norm_num) hr_Gmin_lo
  have hf_Gmin_hi := hill_ratio_le (by norm_num) (by norm_num) hr_Gmin_hi
  have hf_Gmax_lo := hill_ratio_ge (by norm_num) (by norm_num) (by norm_num) hr_Gmax_lo
  have hlog_umin_lo : (208 / 100 : ℝ) ≤ Real.log ((86 : ℝ) / (107 / 10)) :=
    log_ge_of_dyadic (k := 3) (z := 1 / 429) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hlog_umin_hi : Real.log ((87 : ℝ) / (107 / 10)) ≤ (210 / 100 : ℝ) :=
    log_le_of_dyadic (k := 3) (z := 7 / 863) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hlog_umax_hi : Real.log ((4700 : ℝ) / 86) ≤ (401 / 100 : ℝ) :=
    log_le_of_dyadic (k := 5) (z := 487 / 1863) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact gas_of_lk_certificate
    (637576 / 10000000000) (246901 / 1000000) (9 / 100)
    (323333 / 10000) (1 / 20000) 160 (16 / 5) (85 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    86 87 361 (107 / 10) (6 / 100) 4700 (69 / 100000) (1 / 100) (18 / 10)
    (15 / 10000) 140 (1 / 100000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by unfold equilFn; linarith only [hf_Gblo_hi])
    (by unfold equilFn; linarith only [hf_Gbhi_lo])
    (by norm_num) (by norm_num) (by norm_num) (by linarith only [hf_Gmin_lo]) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun Gb h1 h2 => secant_phi_lo_of_bounds (by norm_num) (by norm_num) h1 h2 (by norm_num)
      hlog_umax_hi (by norm_num) (by norm_num))
    (fun Gb h1 h2 => secant_phi_hi_of_bounds (by norm_num) (by norm_num) (by norm_num) h1 h2
      hlog_umin_lo (by norm_num) (by norm_num))
    (fun Gb h1 h2 => secant_psi_min_of_bounds (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) h1 h2 hf_Gblo_lo hf_Gmin_hi (by norm_num) hlog_umin_hi (by norm_num))
    (fun Gb h1 h2 => secant_psi_max_of_bounds (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) h1 h2 (by norm_num) hf_Gmax_lo hf_Gbhi_hi (by norm_num) hlog_umax_hi (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem window_gas :
    WindowGAS
      (369212 / 1000000000 : ℝ) (124217 / 100000 : ℝ) (18146 / 100000 : ℝ)
      (189992 / 10000 : ℝ) (10081 / 10000000000 : ℝ) (102628 / 1000 : ℝ)
      (331137 / 100000 : ℝ) (101688 / 10000 : ℝ) ∧
    WindowGAS
      (637576 / 10000000000 : ℝ) (246901 / 1000000 : ℝ) (9 / 100 : ℝ)
      (323333 / 10000 : ℝ) (1 / 20000 : ℝ) (160 : ℝ)
      (16 / 5 : ℝ) (85 / 4 : ℝ) :=
  ⟨gas_subject7, gas_subject27⟩

lemma WindowGAS.fixed {a b c d e α γ τ : ℝ} (hw : WindowGAS a b c d e α γ τ)
    (hτ : 0 ≤ τ) : GASAtFittedParameters a b c d e α γ τ := by
  have lift : ∀ G I, IsSolution a b c d e α γ τ G I → WindowSolution a b c d e α γ τ G I := by
    intro G I h
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun t ht =>
      ⟨t - τ, ⟨le_rfl, sub_le_self t hτ⟩, h.2.2.2.2 t ht⟩⟩
  refine ⟨hw.1, fun p hp => ?_⟩
  obtain ⟨stab, conv⟩ := hw.2 p hp
  refine ⟨?_, fun G I h => conv G I (lift G I h)⟩
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := stab ε hε
  exact ⟨δ, hδ, fun G I sol => h G I (lift G I sol)⟩

theorem proof :
    GASAtFittedParameters
      (369212 / 1000000000 : ℝ) (124217 / 100000 : ℝ) (18146 / 100000 : ℝ)
      (189992 / 10000 : ℝ) (10081 / 10000000000 : ℝ) (102628 / 1000 : ℝ)
      (331137 / 100000 : ℝ) (101688 / 10000 : ℝ) ∧
    GASAtFittedParameters
      (637576 / 10000000000 : ℝ) (246901 / 1000000 : ℝ) (9 / 100 : ℝ)
      (323333 / 10000 : ℝ) (1 / 20000 : ℝ) (160 : ℝ)
      (16 / 5 : ℝ) (85 / 4 : ℝ) :=
  ⟨window_gas.1.fixed (by norm_num), window_gas.2.fixed (by norm_num)⟩

end Bio.glucose_insulin_sdm_global_stability
