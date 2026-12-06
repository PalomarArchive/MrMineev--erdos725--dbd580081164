import Erdos725Proof.DegSeqRatio
import Erdos725Proof.BinomialModel

/-!
# The ideal weight

`sig d f` is $\sigma^2=\sum_c(f_c-d)^2$ and
`Hw n d s t` is $\exp\bigl(-\tfrac12(1-\sigma_s^2/(nd))(1-\sigma_t^2/(nd))\bigr)$.
The ratio formula of `ratio_near` agrees with the ratio of the weights `binW · Hw`
(`ratio0_near`): the real-variable part is `one_sub_kap_near`.
-/

open Finset Real

namespace Erdos725Proof

variable {n : ℕ}

/-- $\sigma^2=\sum_c(f_c-d)^2$. -/
noncomputable def sig (d : ℕ) (f : Fin n → ℕ) : ℝ := ∑ c, ((f c : ℝ) - d) ^ 2

/-- The correction factor of the ideal weight. -/
noncomputable def Hw (n d : ℕ) (s t : Fin n → ℕ) : ℝ :=
  exp (-(1 / 2) * (1 - sig d s / (n * d)) * (1 - sig d t / (n * d)))

theorem Hw_swap (d : ℕ) (s t : Fin n → ℕ) : Hw n d s t = Hw n d t s := by
  unfold Hw; ring_nf

theorem sig_nonneg (d : ℕ) (f : Fin n → ℕ) : 0 ≤ sig d f := sum_nonneg fun _ _ ↦ sq_nonneg _

theorem sig_add_single (d : ℕ) (s : Fin n → ℕ) (a : Fin n) :
    sig d (s + Pi.single a 1) = sig d s + 2 * ((s a : ℝ) - d) + 1 := by
  classical
  unfold sig
  rw [← add_sum_erase _ _ (mem_univ a), ← add_sum_erase (f := fun c ↦ ((s c : ℝ) - d) ^ 2) _
    (mem_univ a)]
  have h : ∀ c ∈ univ.erase a, (((s + Pi.single a 1 : Fin n → ℕ) c : ℝ) - d) ^ 2
      = ((s c : ℝ) - d) ^ 2 := fun c hc ↦ by
    simp [ne_of_mem_erase hc]
  rw [sum_congr rfl h]
  simp only [Pi.add_apply, Pi.single_eq_same]
  push_cast
  ring

theorem kap_eq {d : ℕ} {t : Fin n → ℕ} (hn : 0 < n) (hd : 0 < d) (ht : ∑ c, t c = n * d) :
    kap t = 1 / n + (sig d t - n * d) / ((n : ℝ) * d) ^ 2 := by
  have hsum : ∑ w, (t w : ℝ) = n * d := by exact_mod_cast ht
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hd' : (d : ℝ) ≠ 0 := by positivity
  have e : ∑ v, (t v : ℝ) * ((t v : ℝ) - 1) = sig d t + n * (d : ℝ) ^ 2 - n * d := by
    have : ∀ v, (t v : ℝ) * ((t v : ℝ) - 1)
        = ((t v : ℝ) - d) ^ 2 + (2 * d - 1) * (t v : ℝ) - (d : ℝ) ^ 2 := fun v ↦ by ring
    simp only [this, sig]
    rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, hsum]
    simp
    ring
  rw [kap, e, hsum]
  field_simp
  ring

/-- `1 - u` between `exp (-u - 2u²)` and `exp (-u)`. -/
theorem one_sub_exp_bounds {u : ℝ} (hu : |u| ≤ 1 / 2) :
    exp (-u - 2 * u ^ 2) ≤ 1 - u ∧ 1 - u ≤ exp (-u) := by
  obtain ⟨h1, h2⟩ := abs_le.mp hu
  constructor
  · have h := add_one_le_exp (u + 2 * u ^ 2)
    have hpos : 0 < 1 + u + 2 * u ^ 2 := by nlinarith
    have e : exp (-u - 2 * u ^ 2) = (exp (u + 2 * u ^ 2))⁻¹ := by rw [← exp_neg]; ring_nf
    rw [e, inv_le_comm₀ (exp_pos _) (by linarith)]
    refine le_trans ?_ (by linarith : 1 + u + 2 * u ^ 2 ≤ exp (u + 2 * u ^ 2))
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    nlinarith [mul_nonneg (sq_nonneg u) (by linarith : (0 : ℝ) ≤ 1 - 2 * u)]
  · linarith [add_one_le_exp (-u)]

/-- $1-y\kappa$ is close to $(1-y/n)e^{-yc}$ when $\kappa=1/n+c$. -/
theorem one_sub_kap_near {N y c hi : ℝ} (hN : 0 < N) (hy0 : 0 ≤ y) (hy : y ≤ hi)
    (hyN : y / N ≤ 1 / 2) (hc : hi * |c| ≤ 1 / 4) :
    ENear (8 * hi ^ 2 * c ^ 2 + 2 * hi ^ 2 * |c| / N) (1 - y * (1 / N + c))
      ((1 - y / N) * exp (-(y * c))) := by
  have hpos : 0 < 1 - y / N := by linarith
  set u : ℝ := y * c / (1 - y / N) with hu
  have hu' : u * (1 - y / N) = y * c := div_mul_cancel₀ _ hpos.ne'
  have e1 : 1 - y * (1 / N + c) = (1 - y / N) * (1 - u) := by
    linear_combination hu'
  have hyc : |y * c| ≤ hi * |c| := by
    rw [abs_mul, abs_of_nonneg hy0]; exact mul_le_mul_of_nonneg_right hy (abs_nonneg _)
  have hu_abs : |u| ≤ 2 * |y * c| := by
    rw [hu, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    nlinarith [abs_nonneg (y * c)]
  have hu2 : |u| ≤ 1 / 2 := by linarith
  have hdiff : |u - y * c| ≤ 2 * |y * c| * (y / N) := by
    have : u - y * c = y * c * (y / N) / (1 - y / N) := by
      rw [eq_div_iff hpos.ne']; linear_combination hu'
    rw [this, abs_div, abs_of_pos hpos, div_le_iff₀ hpos, abs_mul,
      abs_of_nonneg (div_nonneg hy0 hN.le)]
    nlinarith [mul_nonneg (abs_nonneg (y * c)) (div_nonneg hy0 hN.le)]
  obtain ⟨b1, b2⟩ := one_sub_exp_bounds hu2
  have hhi0 : 0 ≤ hi := hy0.trans hy
  have hyN' : y / N ≤ hi / N := div_le_div_of_nonneg_right hy hN.le
  have hγ1 : 2 * u ^ 2 ≤ 8 * hi ^ 2 * c ^ 2 := by
    have h1 : u ^ 2 ≤ (2 * (hi * |c|)) ^ 2 := by
      rw [← sq_abs u]
      exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2
    have h2 : (2 * (hi * |c|)) ^ 2 = 4 * hi ^ 2 * c ^ 2 := by
      rw [mul_pow, mul_pow, sq_abs]; ring
    linarith
  have hγ2 : |u - y * c| ≤ 2 * hi ^ 2 * |c| / N := by
    refine hdiff.trans ?_
    have h1 : 2 * |y * c| * (y / N) ≤ 2 * (hi * |c|) * (hi / N) :=
      mul_le_mul (by linarith) hyN' (div_nonneg hy0 hN.le)
        (by have := abs_nonneg c; positivity)
    refine h1.trans (le_of_eq ?_)
    field_simp
  obtain ⟨d1, d2⟩ := abs_le.mp hγ2
  rw [e1]
  have hnear : ENear (8 * hi ^ 2 * c ^ 2 + 2 * hi ^ 2 * |c| / N) (1 - u) (exp (-(y * c))) := by
    constructor
    · rw [← exp_add]
      exact le_trans (exp_le_exp.mpr (by linarith)) b1
    · rw [← exp_add]
      exact le_trans b2 (exp_le_exp.mpr (by nlinarith [sq_nonneg (hi * c)]))
  exact hnear.const_mul hpos.le

end Erdos725Proof
