module

public import Mathlib

@[expose] public section

/-!
# Erdős Problem 725: an asymptotic formula for the number of Latin rectangles

A $k\times n$ Latin rectangle is a $k\times n$ array with entries in $\{1,\dots,n\}$ in which no
entry is repeated in a row or in a column. Let $L(k,n)$ be their number. Erdős Problem 725 asks
for an asymptotic formula for $L(k,n)$.

This file states that, for every function $k(n)\le n$,
$$L(k,n)\sim (n!)^k\Bigl(\frac{n!}{(n-k)!}\Bigr)^{2n}\frac{((n-k)n)!}{(n^2)!}\,
  e^{-k/2+k/(3n)}\qquad(k<n),$$
and $L(n,n)=L(n-1,n)$ is asymptotic to the same expression with $k$ replaced by $n-1$
(theorem `Erdos725Target.erdos_725`). In particular (theorem `Erdos725Target.latinSquares`) the
number of Latin squares of order $n$ satisfies
$$L(n,n)\sim e^{5/6-n/2}\,\frac{(n!)^{3n}}{(n^2)!}.$$

The definitions `Erdos725.IsLatinRectangle` and `Erdos725.L` are those of
`FormalConjectures/ErdosProblems/725.lean` in `google-deepmind/formal-conjectures`
(commit `ea8e3e198ded6fc73efb7f5653b74b28ac4ae1a8`, Apache-2.0), and `erdos_725` is the statement
`Erdos725.erdos_725` of that file with its open `answer` replaced by `Erdos725Target.answer`.
-/

open Filter Asymptotics

namespace Erdos725

/-- `M` is a $k\times n$ Latin rectangle: `M i j` is the entry in row `i` and column `j`, the
entries are in `Fin n` (standing for $\{1,\dots,n\}$), every row is a permutation of the
entries, and no entry is repeated in a column. -/
abbrev IsLatinRectangle {k n : ℕ} (M : Fin k → Fin n → Fin n) : Prop :=
  (∀ i, Function.Injective (M i)) ∧ ∀ j, Function.Injective fun i ↦ M i j

/-- $L(k,n)$ is the number of $k\times n$ Latin rectangles. Rows, columns and entries are
labelled and the rows are ordered. It is $0$ for $k>n\geq 1$ and $1$ for $k=0$. -/
noncomputable def L (k n : ℕ) : ℕ :=
  Nat.card {M : Fin k → Fin n → Fin n // IsLatinRectangle M}

end Erdos725

namespace Erdos725Target

/-- The closed form
$(n!)^k\,(n!/(n-k)!)^{2n}\,((n-k)n)!/(n^2)!\;e^{-k/2+k/(3n)}$. -/
noncomputable def closedForm (k n : ℕ) : ℝ :=
  (n.factorial : ℝ) ^ k
    * ((n.factorial : ℝ) / ((n - k).factorial : ℝ)) ^ (2 * n)
    * ((((n - k) * n).factorial : ℕ) : ℝ)
    / (((n * n).factorial : ℕ) : ℝ)
    * Real.exp (-(k : ℝ) / 2 + k / (3 * (n : ℝ)))

/-- The proposed answer: the closed form for `k < n`, and its value at `k = n - 1` for `k = n`
(every `(n-1) × n` Latin rectangle has exactly one completion, so `L(n,n) = L(n-1,n)`; the closed
form itself is too small by the factor $e^{1/2}$ at `k = n`). -/
noncomputable def answer (k n : ℕ) : ℝ :=
  if k < n then closedForm k n else closedForm (n - 1) n

/-- **Erdős Problem 725.** For every `k : ℕ → ℕ` with `k n ≤ n`, the number of
`k n × n` Latin rectangles is asymptotic to `answer (k n) n` as `n → ∞`. -/
theorem erdos_725 (k : ℕ → ℕ) (hk : ∀ n, k n ≤ n) :
    (fun n ↦ (Erdos725.L (k n) n : ℝ)) ~[atTop] fun n ↦ answer (k n) n := by
  sorry

/-- **Latin squares.** $L(n,n)\sim e^{5/6-n/2}\,(n!)^{3n}/(n^2)!$. -/
theorem latinSquares :
    (fun n : ℕ ↦ (Erdos725.L n n : ℝ)) ~[atTop] fun n : ℕ ↦
      Real.exp (5 / 6 - (n : ℝ) / 2) * (n.factorial : ℝ) ^ (3 * n)
        / (((n * n).factorial : ℕ) : ℝ) := by
  sorry

end Erdos725Target
