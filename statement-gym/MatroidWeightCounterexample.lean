/-
statement-gym · rep 12 — the counterexample, formalised

Rep 11 relaxed `isMaxWeight_of_exchange` from `[M.Finite]` to `[M.RankFinite]` and closed with a
sentence about `exists_isBase_maxWeight`:

> there `[M.Finite]` is not typing the objective but bounding the candidate set, because the proof
> takes a maximum with `Finset.exists_max_image`. Under `[M.RankFinite]` there may be infinitely
> many bases and the maximum need not be attained.

That sentence was labelled **Unverified**, and by this repository's own rule an unverified claim in
a docstring is exactly what it audits other developments for. This rep makes it a theorem.

## The counterexample

Take the rank-one uniform matroid on `ℕ`: the bases are the one-element subsets. It is
`RankFinite` (every base is finite) and has infinitely many bases. Weight the elements by

    w k = 1 - 1 / (k + 1),

which increases strictly towards `1` and never reaches it. Every base `{a}` weighs `w a < 1`, and
`{a + 1}` is a base that weighs strictly more. So no base has maximum weight, and the
`[M.RankFinite]` version of `exists_isBase_maxWeight` is **false**.

## What has to be built, and why it is cheap

Mathlib has no uniform matroid — `grep -rn "def uniform" Mathlib/Combinatorics/Matroid/` is empty,
and `Constructions.lean` offers only `loopyOn`, `freeOn`, `uniqueBaseOn`. The way in is
`Matroid.ofExistsFiniteIsBase` (`IndepAxioms.lean:496`), which builds a matroid from a base
predicate, the exchange property, and one finite base — and makes the result `RankFinite` by
construction (`ofExistsFiniteIsBase_rankFinite`, `:515`).

Fixing the bases is what makes this cheaper than building the matroid from its independent sets:
the base characterization is then definitional (`ofExistsFiniteIsBase_isBase`, `:511`, is `rfl`),
so no maximality argument is needed anywhere. The exchange property for `{B | B.ncard = 1}` is the
only real obligation: two singletons differ in one element, and swapping it keeps `ncard = 1`.

## What this does *not* say

It does not refute the exchange characterization (`exchange_of_isMaxWeight_rankFinite`): the
single-exchange condition is still equivalent to *local* maximality, and a base whose every
one-element swap is non-improving can still fail to be globally optimal when the optimum is not
attained. That is precisely the failure mode here — the matroid is a witness that "no improving
exchange" is strictly weaker than "maximum weight" when the base set is infinite, which is a
statement about the *objective*, not about the exchange axiom.

Measured on mathlib @ d13f23b7, Lean v4.34.1.
-/
import MatroidWeightRankFinite
import Mathlib.Combinatorics.Matroid.IndepAxioms

open scoped BigOperators

namespace StatementGym

variable {α : Type*}

/-- **The weight of a singleton is the weight of its element.**

`weight` sums over `h.toFinset`, and for `h : ({a} : Set α).Finite` that finset is `{a}`. The
proof has to say so: `Set.Finite.toFinset` is defined by choice, so `h.toFinset = {a}` is not
`rfl`, only a consequence of `h.coe_toFinset`. -/
theorem weight_singleton (w : α → ℝ) (a : α) (h : ({a} : Set α).Finite) :
    weight w h = w a := by
  have htof : h.toFinset = {a} :=
    Finset.coe_inj.mp (by rw [h.coe_toFinset, Finset.coe_singleton])
  rw [weight, htof, Finset.sum_singleton]

/-- The weight ramp `k ↦ 1 - 1/(k+1)`: strictly increasing, bounded above by `1`, never equal
to it. This is the whole content of the counterexample — a bounded monotone sequence with no
maximum, transplanted onto the base set. -/
noncomputable def rampWeight : ℕ → ℝ := fun k => 1 - 1 / ((k : ℝ) + 1)

/-- **The rank-one uniform matroid on `ℕ`**, presented by its bases: `B` is a base iff
`B.ncard = 1`.

Bases, not independent sets: `Matroid.ofExistsFiniteIsBase` asks for the exchange property on
the base predicate (two singletons differ in one element) and one finite base (`{0}`), and it
returns a matroid that is `RankFinite` by construction. Building the same matroid from
`IndepMatroid` would additionally require the maximality axiom, which is where the work would go.

Mathlib has no uniform matroid, so this is new — but it is new *because* it is needed, not as a
library contribution. -/
noncomputable def uniformOne : Matroid ℕ :=
  Matroid.ofExistsFiniteIsBase (E := Set.univ) (IsBase := fun B : Set ℕ => B.ncard = 1)
    ⟨{0}, by simp, Set.finite_singleton 0⟩
    (by
      -- Exchange: `X = {x}` and `Y = {y}`, so swapping `a` for `y` keeps `ncard = 1`.
      intro X Y hX hY a ha
      obtain ⟨x, rfl⟩ := Set.ncard_eq_one.mp hX
      obtain ⟨y, rfl⟩ := Set.ncard_eq_one.mp hY
      have hax : a = x := ha.1
      refine ⟨y, ⟨rfl, ?_⟩, ?_⟩
      · intro hyx
        exact ha.2 (hax.trans hyx.symm)
      · rw [hax]
        simp)
    (by intro B _; exact Set.subset_univ B)

instance uniformOne_rankFinite : uniformOne.RankFinite :=
  Matroid.ofExistsFiniteIsBase_rankFinite Set.univ (fun B : Set ℕ => B.ncard = 1) _ _ _

/-- **`[M.RankFinite]` does not suffice for a maximum-weight base.**

The `[M.RankFinite]` version of `exists_isBase_maxWeight` would read: every matroid whose bases
are finite has a base of maximum weight. `uniformOne` with `rampWeight` refutes it — every base is
a singleton `{a}`, and `{a + 1}` is a strictly heavier base.

Refuting the statement over `α = ℕ` refutes it over an arbitrary `α`: the original theorem
quantifies over all types, so one type on which it fails is enough. -/
theorem exists_isBase_maxWeight_rankFinite_fails :
    ¬ ∀ (M : Matroid ℕ) [M.RankFinite] (w : ℕ → ℝ),
      ∃ B : {B // M.IsBase B}, ∀ B' : {B // M.IsBase B},
        weight w B'.2.finite ≤ weight w B.2.finite := by
  intro h
  obtain ⟨⟨B, hB⟩, hmax⟩ :=
    h (M := uniformOne) (w := rampWeight)
  -- Every base of `uniformOne` is a singleton, by definition of its base predicate.
  have hB1 : B.ncard = 1 := hB
  obtain ⟨a, rfl⟩ := Set.ncard_eq_one.mp hB1
  -- `{a + 1}` is a base, and it is strictly heavier.
  have hbase' : uniformOne.IsBase ({a + 1} : Set ℕ) := by
    show ({a + 1} : Set ℕ).ncard = 1
    simp
  have hle : weight rampWeight (⟨{a + 1}, hbase'⟩ : {B // uniformOne.IsBase B}).2.finite
      ≤ weight rampWeight (⟨{a}, hB⟩ : {B // uniformOne.IsBase B}).2.finite :=
    hmax ⟨{a + 1}, hbase'⟩
  rw [weight_singleton, weight_singleton] at hle
  have hlt : rampWeight a < rampWeight (a + 1) := by
    have h0 : (0 : ℝ) < (a : ℝ) + 1 := by positivity
    have h1 : (a : ℝ) + 1 < ((a + 1 : ℕ) : ℝ) + 1 := by
      push_cast
      linarith
    have h2 : 1 / (((a + 1 : ℕ) : ℝ) + 1) < 1 / ((a : ℝ) + 1) :=
      one_div_lt_one_div_of_lt h0 h1
    simp only [rampWeight]
    linarith
  linarith

end StatementGym
