/-
statement-gym · rep 1 — weighted matroids

Purpose: practise *writing statements*, not proofs. Every `theorem` below ends in `sorry`;
what is being checked is whether the statement compiles, uses the right API, and reads to a
mathematician as saying what it is meant to say.

Mathlib coverage (measured 2026-12-05, mathlib @ d13f23b7, Lean v4.34.1):
  * `Matroid` structure, `IsBase`, `Indep`, exchange axiom — present
    (`Mathlib/Combinatorics/Matroid/Basic.lean:192`)
  * greedy — absent from the whole library
  * weight / sums over bases — absent from `Mathlib/Combinatorics/Matroid/`
So the weighted layer below is new, which is the point of picking this topic.
-/
import Mathlib.Combinatorics.Matroid.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open scoped BigOperators

namespace StatementGym

variable {α : Type*} [Fintype α]

/-- The weight of a set of elements: the sum of `w` over its members.

`Set.toFinset` asks for `[Fintype ↑B]`, and **that instance is not synthesised from
`[Fintype α]`** — Mathlib only provides it for `univ`, `∅`, singletons, `insert`, `∪`, `∩`,
`\` and images (`Mathlib/Data/Set/Finite/Basic.lean:238–333`). So the instance is supplied
here by hand through `Fintype.ofFinite`. Writing this definition is what surfaces that fact;
reading `Set.toFinset`'s signature does not. -/
noncomputable def weight (w : α → ℝ) (B : Set α) : ℝ := by
  classical
  letI : Fintype B := Fintype.ofFinite B
  exact ∑ e ∈ B.toFinset, w e

/-- **A finite matroid has a base of maximum weight.**

Stated over a finite ground *type* (`[Fintype α]`), not merely a finite ground set `M.E`.
That is a real restriction, recorded rather than hidden: with `M.Finite` alone the set of
bases is still finite, but `weight` above would need a `Fintype` instance on the base itself.
Rep 2 relaxes the scope; rep 1 stays narrow on purpose. -/
theorem exists_isBase_maxWeight (M : Matroid α) (w : α → ℝ) :
    ∃ B, M.IsBase B ∧ ∀ B', M.IsBase B' → weight w B' ≤ weight w B := by
  sorry

/-- **Single-exchange optimality is global optimality.**

If no swap of one element of the base `B` for one element outside it produces a heavier
base, then `B` has maximum weight among all bases. This is the mathematical content behind
the greedy algorithm's correctness; the algorithm itself (sort, then fold) is not formalised
here, and that gap is deliberate.

The hypothesis `f ∉ B` is load-bearing. Without it, taking `f ∈ B` makes
`insert f (B \ {e}) = B` a base, so the condition would demand `w f ≤ w e` for unrelated
`e, f ∈ B` — false in general. Such a statement is wrong, not merely clumsy, which makes it
a useful example of why statements need auditing as much as proofs do. -/
theorem isMaxWeight_of_exchange (M : Matroid α) (w : α → ℝ) (B : Set α)
    (hB : M.IsBase B)
    (h : ∀ e ∈ B, ∀ f, f ∉ B → M.IsBase (insert f (B \ {e})) → w f ≤ w e) :
    ∀ B', M.IsBase B' → weight w B' ≤ weight w B := by
  sorry

end StatementGym
