import Erdos725Proof.DegSeqSwitching

/-!
# Realisability of nearly regular degree sequences

`degCount s t ≠ 0` for every balanced pair `(s, t)` whose entries lie in `[d - ρ, d + ρ]`, when
`n (d - ρ)` exceeds a multiple of `(d + ρ)²` (`degCount_pos_of_box`). This replaces the appeal
to Mirsky's theorem in Liebenau–Wormald, Lemma 2.7. The proof uses only the exact identities of
`DegSeqRecursion.lean` and the switching bound of `DegSeqSwitching.lean`: one unit of degree can
be moved between two columns (`degCount_pos_transfer`), and a cell can be added or removed.
-/

open Finset

namespace Erdos725Proof

variable {n : ℕ}

theorem sub_single_add_single {s : Fin n → ℕ} {a : Fin n} (h : 1 ≤ s a) :
    s - Pi.single a 1 + Pi.single a 1 = s := by
  funext c
  by_cases hc : c = a
  · subst hc; simp [Nat.sub_add_cancel h]
  · simp [hc]

theorem edgeCount_eq_zero_of_col {s t : Fin n → ℕ} {a : Fin n} (h : s a = 0) (v : Fin n) :
    edgeCount s t a v = 0 := by
  have := sum_edgeCount_col s t a
  rw [h, zero_mul] at this
  exact (sum_eq_zero_iff.mp this) v (mem_univ v)

theorem edgeCount_eq_zero_of_sym {s t : Fin n → ℕ} {v : Fin n} (h : t v = 0) (a : Fin n) :
    edgeCount s t a v = 0 := by
  have := sum_edgeCount_sym s t v
  rw [h, zero_mul] at this
  exact (sum_eq_zero_iff.mp this) a (mem_univ a)

theorem pathCount_le_edgeCount (s t : Fin n → ℕ) (a v b : Fin n) :
    pathCount s t a v b ≤ edgeCount s t a v := by
  classical
  unfold pathCount edgeCount
  exact card_le_card fun G hG ↦ by
    rw [mem_filter] at hG ⊢; exact ⟨hG.1, hG.2.1⟩

/-- If all degrees are at most `Δ` and `6 Δ² < ∑ s`, a graph with the cell `(a, v)` contains
`(b, v)` in at most half of the cases. -/
theorem two_mul_pathCount_le {s t : Fin n → ℕ} {Δ : ℕ} (hs : ∀ c, s c ≤ Δ) (ht : ∀ w, t w ≤ Δ)
    (hM : 6 * (Δ * Δ) < ∑ c, s c) {a b : Fin n} (hab : a ≠ b) (v : Fin n) :
    2 * pathCount s t a v b ≤ edgeCount s t a v := by
  rcases Nat.eq_zero_or_pos (s a) with h0 | hsa
  · have := pathCount_le_edgeCount s t a v b
    rw [edgeCount_eq_zero_of_col h0] at this ⊢
    omega
  rcases Nat.eq_zero_or_pos (t v) with h0 | htv
  · have := pathCount_le_edgeCount s t a v b
    rw [edgeCount_eq_zero_of_sym h0] at this ⊢
    omega
  set s' := s - Pi.single a 1 with hs'
  set t' := t - Pi.single v 1 with ht'
  have es : s' + Pi.single a 1 = s := sub_single_add_single hsa
  have et : t' + Pi.single v 1 = t := sub_single_add_single htv
  have hs'le : ∀ c, s' c ≤ Δ := fun c ↦ le_trans (by simp [hs']) (hs c)
  have ht'le : ∀ w, t' w ≤ Δ := fun w ↦ le_trans (by simp [ht']) (ht w)
  have hsum : ∑ c, s' c + 1 = ∑ c, s c := by
    rw [← es]; simp [sum_add_distrib]
  have h1 := pathCount_add s' t' hab v
  have h2 := edgeCount_add s' t' a v
  rw [es, et] at h1 h2
  have h3 := edgeCount_mul_le hs'le ht'le b v
  have h4 := edgeCount_mul_le hs'le ht'le a v
  have hb := edgeCount_le s' t' b v
  have ha := edgeCount_le s' t' a v
  set K := ∑ c, s' c - 2 * (Δ * Δ) with hK
  have hK4 : 4 * (Δ * Δ) ≤ K := by omega
  set D := Δ * Δ
  set N := degCount s' t'
  set Eb := edgeCount s' t' b v
  set Ea := edgeCount s' t' a v
  set E := edgeCount s t a v
  set P := pathCount s t a v b
  have hPE : P ≤ Eb := by omega
  have hN : N = E + Ea := by omega
  -- work in ℤ
  have h3' : (Eb : ℤ) * K ≤ D * N := by
    have : Eb * K ≤ D * N := le_trans h3 (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    exact_mod_cast this
  have h4' : (Ea : ℤ) * K ≤ D * E := by
    have : Ea * K ≤ D * E := by rw [hN] at h4; simpa using h4
    exact_mod_cast this
  have hK4' : (4 : ℤ) * D ≤ K := by exact_mod_cast hK4
  have hPE' : (P : ℤ) ≤ Eb := by exact_mod_cast hPE
  have hN' : (N : ℤ) = E + Ea := by exact_mod_cast hN
  have hD0 : (0 : ℤ) ≤ D := by positivity
  have hE0 : (0 : ℤ) ≤ E := by positivity
  have hP0 : (0 : ℤ) ≤ P := by positivity
  have hEa0 : (0 : ℤ) ≤ Ea := by positivity
  have hEb0 : (0 : ℤ) ≤ Eb := by positivity
  rcases Nat.eq_zero_or_pos K with hK0 | hKpos
  · have : D = 0 := by omega
    have hΔ : Δ = 0 := by
      have : Δ * Δ = 0 := this
      simpa using this
    have := hs a; omega
  have hKpos' : (0 : ℤ) < K := by exact_mod_cast hKpos
  -- P K² ≤ D (K + D) E and D (K + D) ≤ 5 K² / 16
  have s1 : (P : ℤ) * K * K ≤ D * (K + D) * E := by
    have a1 : (P : ℤ) * K ≤ D * N := le_trans (mul_le_mul_of_nonneg_right hPE' hKpos'.le) h3'
    have a2 : (N : ℤ) * K ≤ (K + D) * E := by rw [hN']; nlinarith
    calc (P : ℤ) * K * K ≤ D * N * K := mul_le_mul_of_nonneg_right a1 hKpos'.le
      _ = D * (N * K) := by ring
      _ ≤ D * ((K + D) * E) := mul_le_mul_of_nonneg_left a2 hD0
      _ = D * (K + D) * E := by ring
  have s2 : (16 : ℤ) * (D * (K + D)) ≤ 5 * (K * K) := by nlinarith
  have s3 : (2 : ℤ) * P * (K * K) ≤ E * (K * K) := by nlinarith [mul_nonneg hE0 (mul_nonneg hKpos'.le hKpos'.le)]
  have : (2 : ℤ) * P ≤ E := le_of_mul_le_mul_right s3 (by positivity)
  exact_mod_cast this

/-- One unit of degree can be moved from column `a` to column `b`. -/
theorem degCount_pos_transfer {s t : Fin n → ℕ} {Δ : ℕ} {a b : Fin n}
    (hs : ∀ c, (s + Pi.single a 1 : Fin n → ℕ) c ≤ Δ) (ht : ∀ w, t w ≤ Δ)
    (hM : 6 * (Δ * Δ) < ∑ c, s c) (h : 0 < degCount (s + Pi.single a 1) t) :
    0 < degCount (s + Pi.single b 1) t := by
  by_cases hab : a = b
  · subst hab; exact h
  by_contra h0
  have h0 : degCount (s + Pi.single b 1) t = 0 := by omega
  have hc := ratio_counting s t hab
  have hz : ∑ v, pathCount (s + Pi.single b 1) t a v b = 0 :=
    sum_eq_zero fun v _ ↦ Nat.eq_zero_of_le_zero
      (h0 ▸ (pathCount_le_edgeCount _ _ _ _ _).trans (edgeCount_le _ _ _ _))
  rw [h0, hz] at hc
  have hM' : 6 * (Δ * Δ) < ∑ c, (s + Pi.single a 1 : Fin n → ℕ) c := by
    simp only [Pi.add_apply, sum_add_distrib, sum_pi_single', mem_univ, if_true]; omega
  have hle : 2 * ∑ v, pathCount (s + Pi.single a 1) t a v b
      ≤ (s a + 1) * degCount (s + Pi.single a 1) t := by
    rw [mul_sum]
    have := sum_edgeCount_col (s + Pi.single a 1) t a
    simp only [Pi.add_apply, Pi.single_eq_same] at this
    rw [← this]
    exact sum_le_sum fun v _ ↦ two_mul_pathCount_le hs ht hM' hab v
  have : 0 < (s a + 1) * degCount (s + Pi.single a 1) t := Nat.mul_pos (by omega) h
  omega

/-- A cell can be added. -/
theorem degCount_pos_add {s t : Fin n → ℕ} {Δ : ℕ} (hs : ∀ c, s c ≤ Δ) (ht : ∀ w, t w ≤ Δ)
    (hM : 2 * (Δ * Δ) < ∑ c, s c) (h : 0 < degCount s t) (a v : Fin n) :
    0 < degCount (s + Pi.single a 1) (t + Pi.single v 1) := by
  have h2 := edgeCount_add s t a v
  have h4 := edgeCount_mul_le hs ht a v
  have hle := edgeCount_le (s + Pi.single a 1) (t + Pi.single v 1) a v
  by_contra h0
  have h0' : edgeCount (s + Pi.single a 1) (t + Pi.single v 1) a v = 0 := by omega
  rw [h0', zero_add] at h2
  rw [h2, Nat.sub_self, mul_zero] at h4
  have hK : 0 < ∑ c, s c - 2 * (Δ * Δ) := by omega
  have := Nat.eq_zero_of_le_zero h4
  rcases Nat.mul_eq_zero.mp this with h' | h' <;> omega

/-- A cell can be removed. -/
theorem degCount_pos_remove {s t : Fin n → ℕ} {Δ : ℕ} {a v : Fin n} (hs : ∀ c, s c ≤ Δ)
    (ht : ∀ w, (t + Pi.single v 1 : Fin n → ℕ) w ≤ Δ) (hM : 6 * (Δ * Δ) + 1 < ∑ w, t w)
    (h : 0 < degCount (s + Pi.single a 1) (t + Pi.single v 1)) : 0 < degCount s t := by
  have hsum := sum_edgeCount_col (s + Pi.single a 1) (t + Pi.single v 1) a
  have hpos : 0 < ∑ w, edgeCount (s + Pi.single a 1) (t + Pi.single v 1) a w := by
    rw [hsum]; exact Nat.mul_pos (by simp) h
  obtain ⟨w, -, hw⟩ := exists_ne_zero_of_sum_ne_zero hpos.ne'
  have htw : 1 ≤ (t + Pi.single v 1 : Fin n → ℕ) w := by
    by_contra h0
    exact hw (edgeCount_eq_zero_of_sym (by omega) a)
  set t'' := (t + Pi.single v 1 : Fin n → ℕ) - Pi.single w 1 with ht''
  have e1 : t'' + Pi.single w 1 = t + Pi.single v 1 := sub_single_add_single htw
  have h2 := edgeCount_add s t'' a w
  rw [e1] at h2
  have hN : 0 < degCount s t'' := by
    have := Nat.pos_of_ne_zero hw; omega
  by_cases hwv : w = v
  · have : t'' = t := by
      funext c; subst hwv
      by_cases hc : c = w
      · subst hc; simp [ht'']
      · simp [ht'']
    rwa [this] at hN
  · have htw1 : 1 ≤ t w := by simpa [hwv] using htw
    set t₀ := t - Pi.single w 1 with ht₀
    have e2 : t₀ + Pi.single w 1 = t := sub_single_add_single htw1
    have e3 : t'' = t₀ + Pi.single v 1 := by
      funext c
      by_cases hc : c = w
      · subst hc; simp [ht'', ht₀, hwv]
      · simp [ht'', ht₀, hc]
    rw [e3, degCount_swap] at hN
    have hb : ∀ c, (t₀ + Pi.single v 1 : Fin n → ℕ) c ≤ Δ := by
      intro c
      refine le_trans ?_ (ht c)
      simp only [Pi.add_apply, ht₀, Pi.sub_apply]
      omega
    have hsumt : ∑ c, t₀ c + 1 = ∑ c, t c := by
      rw [← e2]; simp [sum_add_distrib]
    have := degCount_pos_transfer (b := w) hb hs (by omega) hN
    rwa [e2, degCount_swap] at this

end Erdos725Proof
