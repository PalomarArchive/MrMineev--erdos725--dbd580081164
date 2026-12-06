import Erdos725Proof.IdealWeight
import Erdos725Proof.HyperTail

/-!
# Second moment of $\sigma^2$ of the column degrees of a uniform graph with `m` cells

`Qc G` counts the ordered pairs of distinct cells of `G` in the same column, so that
$\sigma^2(G)-nd=Q(G)-nd^2$ for graphs with `nd` cells.  Its first two moments over the graphs
with `m` cells are computed from the numbers `cInc n m k` $=\binom{n^2-k}{m-k}$ of graphs
containing `k` given cells.
-/

open Finset

namespace Erdos725Proof

variable {n : ℕ}

theorem card_superset {α : Type*} [Fintype α] [DecidableEq α] (T : Finset α) {m : ℕ}
    (hT : T.card ≤ m) :
    ((powersetCard m (univ : Finset α)).filter fun G ↦ T ⊆ G).card
      = (Fintype.card α - T.card).choose (m - T.card) := by
  have key := card_filter_inter_card T hT
  rw [Nat.choose_self, one_mul, card_compl] at key
  rw [← key]
  congr 1
  refine filter_congr fun G _ ↦ ?_
  constructor
  · intro h; rw [inter_eq_right.mpr h]
  · intro h; exact inter_eq_right.mp (eq_of_subset_of_card_le inter_subset_right h.ge)

/-- The number of graphs with `m` cells containing `k` given cells. -/
def cInc (n m k : ℕ) : ℕ := (n * n - k).choose (m - k)

theorem card_superset_graph (T : Graph n) {m : ℕ} (hT : T.card ≤ m) :
    ((powersetCard m (univ : Graph n)).filter fun G ↦ T ⊆ G).card = cInc n m T.card := by
  rw [card_superset T hT, Fintype.card_prod, Fintype.card_fin, cInc]

theorem cInc_zero (n m : ℕ) : cInc n m 0 = (n * n).choose m := rfl

theorem cInc_succ_le {m k : ℕ} (hk : k < m) (hm : m ≤ n * n) : cInc n m (k + 1) ≤ cInc n m k := by
  unfold cInc
  have e1 : n * n - k = (n * n - (k + 1)) + 1 := by omega
  have e2 : m - k = (m - (k + 1)) + 1 := by omega
  rw [e1, e2, Nat.choose_succ_succ]
  exact Nat.le_add_right _ _

theorem cInc_anti {m k l : ℕ} (hkl : k ≤ l) (hl : l ≤ m) (hm : m ≤ n * n) :
    cInc n m l ≤ cInc n m k := by
  induction l, hkl using Nat.le_induction with
  | base => exact le_rfl
  | succ l _ ih => exact (cInc_succ_le (by omega) hm).trans (ih (by omega))

theorem cInc_succ {m k : ℕ} (hk : k < m) (hm : m ≤ n * n) :
    (cInc n m (k + 1) : ℝ) * ((n : ℝ) * n - k) = cInc n m k * ((m : ℝ) - k) := by
  have h := Nat.add_one_mul_choose_eq (n * n - (k + 1)) (m - (k + 1))
  have e1 : n * n - (k + 1) + 1 = n * n - k := by omega
  have e2 : m - (k + 1) + 1 = m - k := by omega
  rw [e1, e2] at h
  have h' := congrArg (Nat.cast : ℕ → ℝ) h
  push_cast [Nat.cast_sub (by omega : k ≤ n * n), Nat.cast_sub hk.le] at h'
  unfold cInc
  linarith

/-- Ordered pairs of distinct cells in the same column. -/
def sameCol (n : ℕ) : Finset ((Fin n × Fin n) × (Fin n × Fin n)) :=
  univ.filter fun π ↦ π.1.1 = π.2.1 ∧ π.1 ≠ π.2

/-- The number of ordered pairs of distinct cells of `G` in the same column. -/
def Qc (G : Graph n) : ℕ := ((sameCol n).filter fun π ↦ π.1 ∈ G ∧ π.2 ∈ G).card

theorem Qc_eq (G : Graph n) : Qc G = ∑ a, (colDeg G a * colDeg G a - colDeg G a) := by
  classical
  rw [Qc, card_eq_sum_card_fiberwise (f := fun π ↦ π.1.1) (t := univ) (fun _ _ ↦ mem_coe.mpr (mem_univ _))]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [colDeg, ← offDiag_card]
  congr 1
  ext π
  simp only [sameCol, colCells, mem_filter, mem_univ, true_and, mem_offDiag]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩
    exact ⟨⟨h3, h5⟩, ⟨h4, h1 ▸ h5⟩, h2⟩
  · rintro ⟨⟨h3, h5⟩, ⟨h4, h6⟩, h2⟩
    exact ⟨⟨⟨h5.trans h6.symm, h2⟩, h3, h4⟩, h5⟩

theorem colDeg_univ (a : Fin n) : colDeg (univ : Graph n) a = n := by
  rw [colDeg_eq_card_filter]; simp

theorem card_sameCol (n : ℕ) : (sameCol n).card = n * (n * n - n) := by
  have h := Qc_eq (univ : Graph n)
  simp only [Qc, mem_univ, and_self, filter_true_of_mem, implies_true, colDeg_univ, sum_const,
    card_univ, Fintype.card_fin, smul_eq_mul] at h
  exact h

/-- $\sigma^2-nd=Q-nd^2$ for graphs with `nd` cells. -/
theorem sig_colDeg {d : ℕ} {G : Graph n} (hG : G.card = n * d) :
    sig d (colDeg G) - (n : ℝ) * d = (Qc G : ℝ) - n * (d : ℝ) ^ 2 := by
  have hsum : ∑ a, (colDeg G a : ℝ) = n * d := by
    have := sum_colDeg G; rw [hG] at this; exact_mod_cast this
  have hQ : (Qc G : ℝ) = ∑ a, ((colDeg G a : ℝ) ^ 2 - colDeg G a) := by
    rw [Qc_eq]; push_cast
    refine sum_congr rfl fun a _ ↦ ?_
    rw [Nat.cast_sub (Nat.le_mul_self _)]; push_cast; ring
  have hs : sig d (colDeg G) = ∑ a, (((colDeg G a : ℝ) ^ 2 - colDeg G a)
      + (1 - 2 * d) * (colDeg G a : ℝ) + (d : ℝ) ^ 2) := by
    unfold sig
    exact sum_congr rfl fun a _ ↦ by ring
  rw [hs, sum_add_distrib, sum_add_distrib, ← mul_sum, hsum, ← hQ]
  simp
  ring

/-- First moment of `Qc`. -/
theorem sum_Qc {m : ℕ} (hm : 2 ≤ m) :
    ∑ G ∈ powersetCard m (univ : Graph n), Qc G = (sameCol n).card * cInc n m 2 := by
  classical
  simp only [Qc, card_filter]
  rw [sum_comm, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun π hπ ↦ ?_
  have hne : π.1 ≠ π.2 := (mem_filter.mp hπ).2.2
  rw [← card_filter, ← card_pair hne, ← card_superset_graph _ (by rw [card_pair hne]; exact hm)]
  congr 1
  refine filter_congr fun G _ ↦ ?_
  simp [insert_subset_iff]

end Erdos725Proof
