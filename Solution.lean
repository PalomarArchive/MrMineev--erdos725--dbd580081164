module

public import Erdos725Proof

@[expose] public section

/-!
# Erdős Problem 725: the proofs of the statements of `Challenge.lean`

The definitions `Erdos725.L`, `Erdos725Target.closedForm` and `Erdos725Target.answer` used here
are those of `Erdos725Def.lean` and `Erdos725Target.lean`; they are the same as in
`Challenge.lean`.
-/

open Filter Asymptotics

namespace Erdos725Target

/-- **Erdős Problem 725.** For every `k : ℕ → ℕ` with `k n ≤ n`, the number of
`k n × n` Latin rectangles is asymptotic to `answer (k n) n` as `n → ∞`. -/
theorem erdos_725 (k : ℕ → ℕ) (hk : ∀ n, k n ≤ n) :
    (fun n ↦ (Erdos725.L (k n) n : ℝ)) ~[atTop] fun n ↦ answer (k n) n :=
  Erdos725Proof.erdos725_statement k hk

/-- **Latin squares.** $L(n,n)\sim e^{5/6-n/2}\,(n!)^{3n}/(n^2)!$. -/
theorem latinSquares :
    (fun n : ℕ ↦ (Erdos725.L n n : ℝ)) ~[atTop] fun n : ℕ ↦
      Real.exp (5 / 6 - (n : ℝ) / 2) * (n.factorial : ℝ) ^ (3 * n)
        / (((n * n).factorial : ℕ) : ℝ) :=
  Erdos725Proof.squares_of_uniform Erdos725Proof.sharp_flatnessUniform
    (Erdos725Proof.regCountUniform_of_inputs Erdos725Proof.regCountMid
      Erdos725Proof.regCountSparse)
    (Erdos725Proof.ThmC.theoremCUniform_of Erdos725Proof.Spectral.thmCApriori
      Erdos725Proof.Spectral.thmCFour)

end Erdos725Target
