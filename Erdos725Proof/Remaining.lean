module

public import Erdos725Proof.AssemblyMain
public import Erdos725Proof.RegSparseInput
public import Erdos725Proof.SharpMain
public import Erdos725Proof.ThmCMain
public import Erdos725Proof.SpectralFour
public import Erdos725Proof.MidAsymp

@[expose] public section

/-!
# Erdős Problem 725: the final theorem

`Flatness` (Section 5) and `RegCountSparse` are theorems, so the target `Statement` follows from
the regular-graph count in the middle range `RegCountMid` and Theorem `thm:C` alone.
`RegCountMid` is `regCountMid` (`MidAsymp.lean`), proved in this project along the lines of
Liebenau and Wormald. Hence `erdos725_statement`.

Section 9 reduces `TheoremC` further to the two Section 8 statements `ThmC.ThmCApriori`
(`lem:apriori`) and `ThmC.ThmCFour` (`cor:four`), which are `Spectral.thmCApriori` and
`Spectral.thmCFour`.  Hence `statement_of_regCountMid`: only `RegCountMid` remains.
-/

namespace Erdos725Proof

/-- The target statement from `RegCountMid` and `TheoremC`. -/
theorem statement_of_remaining (hM : RegCountMid) (hC : TheoremC) :
    Erdos725Target.Statement :=
  statement_of_inputs sharp_flatness hM regCountSparse hC

/-- The target statement from the middle-range regular-graph count and the two Section 8 statements
that Section 9 uses. -/
theorem statement_of_section8 (hM : RegCountMid) (hA : ThmC.ThmCApriori)
    (hF : ThmC.ThmCFour) : Erdos725Target.Statement :=
  statement_of_remaining hM (ThmC.theoremC_of hA hF)

/-- The target statement from the middle-range regular-graph count and `cor:four`. -/
theorem statement_of_mid_of_thmCFour (hM : RegCountMid) (hF : ThmC.ThmCFour) :
    Erdos725Target.Statement :=
  statement_of_section8 hM Spectral.thmCApriori hF

/-- **Erdős Problem 725 from the middle-range regular-graph count alone**: Theorem C is now proved
unconditionally (`Spectral.thmCApriori`, `lem:apriori`, and `Spectral.thmCFour`, `cor:four`), so
`RegCountMid` is the only remaining hypothesis. -/
theorem statement_of_regCountMid (hM : RegCountMid) : Erdos725Target.Statement :=
  statement_of_section8 hM Spectral.thmCApriori Spectral.thmCFour

/-- **Erdős Problem 725**: `L(k(n), n) ~ answer(k(n), n)` for every `k` with `k n ≤ n`, where `L`
is `Erdos725.L` of the formal-conjectures library and `answer` is the explicit closed form of
`Erdos725Target.lean`. No hypotheses. -/
theorem erdos725_statement : Erdos725Target.Statement :=
  statement_of_regCountMid regCountMid

end Erdos725Proof
