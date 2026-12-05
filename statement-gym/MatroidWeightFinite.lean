/-
statement-gym · rep 2 — weighted matroids, finite ground set

Rep 1 assumed `[Fintype α]`: the whole *type* is finite. That is stronger than the
mathematical hypothesis, which only needs the ground set `M.E` to be finite — `α` itself
may be infinite, with the matroid living on a finite subset of it.

Rep 2 relaxes `[Fintype α]` to `[M.Finite]`. The meaning of the theorem does not change;
its scope and its encoding do. Three things break on the way, and each fix is a fact that
reading the API does not give you:

  1. `Set.toFinset` needs `[Fintype ↑B]`, which no longer exists. The replacement is
     `Set.Finite.toFinset (h : B.Finite) : Finset α`
     (`Mathlib/Data/Set/Finite/Basic.lean:75`), which builds the `Fintype` instance by
     choice instead of asking for one.
  2. `B.Finite` for a base comes from `IsBase.finite [M.RankFinite]`
     (`Basic.lean:443`), and `[M.Finite] → [M.RankFinite]` is the instance
     `rankFinite_of_finite` (`Basic.lean:255`). So `[M.Finite]` alone is enough — for
     *bases*. For an arbitrary `X : Set α` one still needs `M.set_finite X (X ⊆ M.E)`.
  3. Quantifying over bases as `∃ B, M.IsBase B ∧ ∀ B', M.IsBase B' → …` forces every
     occurrence of `weight` to carry its own finiteness proof, which buries the
     inequality in proof terms. Mathlib already provides `Nonempty {B // M.IsBase B}`
     (`Basic.lean:217`), so quantifying over the subtype `{B // M.IsBase B}` removes the
     noise — and `subtype_form_iff` below states that this is a change of presentation,
     not of meaning.
  4. Surface syntax is asymmetric: `∀ x (h : p x), …` parses, `∃ x (h : p x), …` does not
     ("unexpected token '('"). The `∃` form has to be written `∃ x, ∃ h : p x, …`, and
     then the type of a later `∀` binder may need to be given explicitly
     (`∀ (B' : Set α) (hB' : …)`), because the binder type of `B'` cannot be inferred
     from `M.IsBase B'` alone. Both had to be hit to be believed.

Measured on mathlib @ d13f23b7, Lean v4.34.1.
-/
import Mathlib.Combinatorics.Matroid.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max

open scoped BigOperators

namespace StatementGym

variable {α : Type*}

/-- Rep 1's hypothesis implies rep 2's, so the move to `[M.Finite]` is a relaxation and
not a change of subject. Machine-checked rather than asserted in prose:
`[Fintype α] → [Finite α]` is core, and `finite_of_finite` finishes the job. -/
theorem finite_of_fintype (M : Matroid α) [Fintype α] : M.Finite :=
  inferInstance

/-- The weight of a finite set: `∑ w e` over its elements.

`Set.Finite.toFinset` replaces `Set.toFinset` whenever no `[Fintype ↑B]` instance is
available. The definition mentions a proof, but `B.Finite` is a proposition, so by proof
irrelevance the value does not depend on which proof is passed (`weight_congr` below).
Carrying the proof is the price of dropping `[Fintype α]`; `baseWeight` repays it at the
level where the theorems are stated. -/
noncomputable def weight (w : α → ℝ) {B : Set α} (hB : B.Finite) : ℝ :=
  ∑ e ∈ hB.toFinset, w e

/-- `weight` does not depend on the finiteness proof. True by proof irrelevance; stated
because a definition that mentions a proof obliges its user to say so.

Proved (rep 5): the claim in `weight`'s docstring is machine-checked here, not merely
asserted. -/
theorem weight_congr (w : α → ℝ) {B : Set α} (h₁ h₂ : B.Finite) :
    weight w h₁ = weight w h₂ := by
  rw [Subsingleton.elim h₁ h₂]

/-- The weight of a base. `{B // M.IsBase B}` is the type of bases of `M`, and
`[M.Finite]` makes each of them finite through `IsBase.finite`. This wrapper is what keeps
the theorem statements below free of proof terms. -/
noncomputable def baseWeight (M : Matroid α) [M.Finite] (w : α → ℝ)
    (B : {B // M.IsBase B}) : ℝ :=
  weight w B.2.finite

/-- **A matroid with finite ground set has a base of maximum weight.**

Same statement as rep 1's `exists_isBase_maxWeight`, with `[Fintype α]` replaced by
`[M.Finite]`. These are different hypotheses: `[Fintype α]` makes the ambient type finite,
`[M.Finite]` makes only `M.E` finite, so `α` may be infinite and the theorem still applies.
The converse implication holds through `finite_of_finite`, hence a strict relaxation.

Proved (rep 8) by taking the maximum over an explicit `Finset` of candidates rather than by
sorting. The candidates have to be *finsets*, not sets: the powerset of `M.ground_finite.toFinset`
is a `Finset (Finset α)`, so the base `B'` arriving as a `Set α` must be converted with
`B'.finite.toFinset` before the maximality hypothesis applies, and converted back with
`Set.Finite.coe_toFinset` after. Both directions are recorded in the proof, not elided. -/
theorem exists_isBase_maxWeight (M : Matroid α) [M.Finite] (w : α → ℝ) :
    ∃ B : {B // M.IsBase B}, ∀ B' : {B // M.IsBase B},
      baseWeight M w B' ≤ baseWeight M w B := by
  classical
  -- Name the ground set as a finset first. Without this `set`, rewriting `M.E` by
  -- `M.ground_finite.coe_toFinset` fails: every occurrence of `M.E` in the goal sits inside
  -- `M.ground_finite.toFinset`, and abstracting it breaks that term's proof argument
  -- ("motive is not type correct").
  set E : Finset α := M.ground_finite.toFinset with hE
  have hEcoe : (↑E : Set α) = M.E := by rw [hE]; exact M.ground_finite.coe_toFinset
  -- Every base is a subset of `M.E`, so the bases all appear in this finite list of candidates.
  set s : Finset (Finset α) := E.powerset.filter (fun C => M.IsBase (↑C : Set α)) with hs
  have hpow : ∀ C : Finset α, C ∈ E.powerset ↔ (↑C : Set α) ⊆ M.E := by
    intro C
    rw [Finset.mem_powerset, ← hEcoe, Finset.coe_subset]
  have hmem : ∀ C : Finset α, C ∈ s ↔ M.IsBase (↑C : Set α) := by
    intro C
    have h := hpow C
    simp only [hs, Finset.mem_filter, h]
    exact ⟨fun h' => h'.2, fun h' => ⟨M.subset_ground _ h', h'⟩⟩
  have hne : s.Nonempty := by
    obtain ⟨C, hC⟩ := M.exists_isBase
    refine ⟨hC.finite.toFinset, (hmem _).2 ?_⟩
    rw [hC.finite.coe_toFinset]
    exact hC
  obtain ⟨B, hBs, hmax⟩ := Finset.exists_max_image s (fun C => ∑ e ∈ C, w e) hne
  have hB : M.IsBase (↑B : Set α) := (hmem B).1 hBs
  refine ⟨⟨(↑B : Set α), hB⟩, ?_⟩
  -- `weight` unfolds to a sum over `B'.finite.toFinset`, which is `B'` again as a finset.
  have htofin : ∀ (C : Finset α) (h : (↑C : Set α).Finite), h.toFinset = C :=
    fun C h => Finset.coe_inj.mp h.coe_toFinset
  rintro ⟨B', hB'⟩
  show weight w hB'.finite ≤ weight w hB.finite
  rw [show weight w hB'.finite = ∑ e ∈ hB'.finite.toFinset, w e from rfl,
      show weight w hB.finite = ∑ e ∈ B, w e from by
        rw [weight, htofin B hB.finite]]
  exact hmax _ ((hmem _).2 (by rw [hB'.finite.coe_toFinset]; exact hB'))

/-- **Single-exchange optimality is global optimality** (finite ground set version).

The mathematical content of rep 1 is unchanged; only the scope moved to `[M.Finite]`.
`B.1` is the underlying set of the base, and the hypothesis `f ∉ B.1` is still load-bearing
for the reason recorded in rep 1: without it, `insert f (B \ {e}) = B` is a base and the
condition would demand `w f ≤ w e` for unrelated `e, f ∈ B`.

The greedy algorithm itself — sort the elements, fold, accept what keeps independence —
was rep 3, and `greedy_maxWeight` (rep 7) proves optimality **without going through this
theorem**. So this is no longer a step on the way to anything: it is a true statement about
exchange-local optimality that the development does not use.

Kept rather than deleted — deleting a statement is precisely the move this repository audits
other developments for — but the honest label is "unused", and the theorem that made it
unused is `greedy_maxWeight`. Nor can `greedy_maxWeight` discharge it: greedy produces one
particular optimal base, while this theorem starts from an *arbitrary* exchange-local one.

Rep 8 measured what discharging it would cost, and the rep-7 guess ("would go through the
base-exchange axiom directly") was **wrong**. `M.IsBase.exchange` is one-directional: from
`e ∈ B₁ \ B₂` it yields `y ∈ B₂ \ B₁` with `insert y (B₁ \ {e})` a base, i.e. the element
*added* comes from the first base and the element *removed* is chosen existentially from the
second. The argument needs both directions for the *same* pair `{e, f}`: the improving base
`insert f (B \ {e})` and the base `insert e (B' \ {f})` that survives optimality. Taking
`B'` optimal and meeting `B` in as many elements as possible, the axiom gives only the second:
for `e ∈ B \ B'` it produces `f ∈ B' \ B` with `insert e (B' \ {f})` a base, and if `w f ≤ w e`
that base is still optimal while meeting `B` in one more element — a contradiction, so the
axiom's `f` is strictly heavier. That is the half which does *not* contradict the hypothesis.

What the one-directional axiom does settle is the case of pairwise distinct weights: let `z` be
the heaviest element of `B Δ B'` with `B'` optimal. If `z ∈ B' \ B`, exchange `z` into `B` for
some `y ∈ B \ B'`; distinctness plus maximality of `z` give `w y < w z`, and the hypothesis is
violated. If `z ∈ B \ B'`, exchange `z` into `B'` for some `f ∈ B' \ B`; `w f < w z` makes that
base strictly heavier than `B'`, contradiction. **Unverified** in Lean — the reduction is
written, not checked, and it is the first item of rep 9.

The tie case is where it breaks: `w y = w z` is compatible with both "`z` is heaviest" and the
hypothesis, and then no single one-directional exchange improves anything. As far as this rep
can see, closing it requires the symmetric exchange theorem (Brualdi): for bases `A, B` and
`a ∈ A \ B` there is `b ∈ B \ A` with both `A - a + b` and `B - b + a` bases. That theorem is
absent from Mathlib — `grep -rn "Brualdi\|symmetric exchange" Mathlib/` is empty, and nothing
under `Mathlib/Combinatorics/Matroid/` produces a base by inserting in both directions for one
pair. So this `sorry` is not a missing three-line `simp`; it is a missing theorem. -/
theorem isMaxWeight_of_exchange (M : Matroid α) [M.Finite] (w : α → ℝ)
    (B : {B // M.IsBase B})
    (h : ∀ e ∈ B.1, ∀ f, f ∉ B.1 → M.IsBase (insert f (B.1 \ {e})) → w f ≤ w e) :
    ∀ B' : {B // M.IsBase B}, baseWeight M w B' ≤ baseWeight M w B := by
  sorry

/-- **The subtype encoding is a presentation, not a strengthening.**

The left side quantifies over `{B // M.IsBase B}`; the right side quantifies over sets with
an explicit `M.IsBase` hypothesis, which is how rep 1 was written. The two are equivalent —
this is the statement that licenses reading `exists_isBase_maxWeight` above as the same
theorem as rep 1's, and it is the kind of claim this repository audits other people's
formalizations for making silently.

Proved (rep 8), and the proof is the point: neither direction needs a rewrite. `baseWeight M w
⟨B, hB⟩` is *definitionally* `weight w hB.finite`, so the two sides are not merely equivalent
— they are the same proposition up to where the pair is destructured. Had this been false, the
licence to read the two theorems as one would have been a genuine lemma; being true by `rfl`
is what makes the claim "a presentation, not a strengthening" exact rather than approximate. -/
theorem subtype_form_iff (M : Matroid α) [M.Finite] (w : α → ℝ) :
    (∃ B : {B // M.IsBase B}, ∀ B' : {B // M.IsBase B},
        baseWeight M w B' ≤ baseWeight M w B)
      ↔ ∃ B, ∃ hB : M.IsBase B, ∀ (B' : Set α) (hB' : M.IsBase B'),
        weight w hB'.finite ≤ weight w hB.finite := by
  -- Both directions are the same term: `baseWeight M w ⟨B, hB⟩` is *definitionally*
  -- `weight w hB.finite`, so the subtype and the explicit-hypothesis forms differ only in
  -- where the pair is destructured. No rewriting is needed, which is itself the content:
  -- the two statements are not merely equivalent, they are the same proposition up to
  -- binders.
  exact ⟨fun ⟨⟨B, hB⟩, hmax⟩ => ⟨B, hB, fun B' hB' => hmax ⟨B', hB'⟩⟩,
    fun ⟨B, hB, hmax⟩ => ⟨⟨B, hB⟩, fun B' => hmax B'.1 B'.2⟩⟩

end StatementGym
