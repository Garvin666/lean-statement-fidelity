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
import SymmExchange
import Mathlib.Combinatorics.Matroid.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic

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


/-- **The subtype encoding is a presentation, not a strengthening.**

The left side quantifies over `{B // M.IsBase B}`; the right side quantifies over sets with
an explicit `M.IsBase` hypothesis, which is how rep 1 was written. The two are equivalent —
this is the statement that licenses reading `exists_isBase_maxWeight` above as the
same theorem as rep 1's, and it is the kind of claim this repository audits other
people's formalizations for making silently.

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

/-- **One exchange changes the weight by one term.**

`weight` is a sum over a finset, so replacing `e` by `f` in a finite set `C` changes the total
by `w f - w e`. `he : e ∈ C` makes the removal lose a term; `hf : f ∉ C` makes the insertion
add one. Both are needed: without them `insert f (C \ {e})` either adds nothing or removes
nothing, and the identity is false.

This is the lemma the whole weighted layer was missing: every argument about "this exchange
improves the weight" goes through it, and it is also the only place where `weight`'s
`Set.Finite.toFinset` encoding has to be related to `Finset.erase` / `Finset.insert`. -/
theorem weight_insert_sdiff (w : α → ℝ) {C : Set α} (hC : C.Finite) {e f : α}
    (he : e ∈ C) (hf : f ∉ C) (hE : (insert f (C \ {e})).Finite) :
    weight w hE = weight w hC - w e + w f := by
  classical
  -- `hE.toFinset` is `hC.toFinset` with `e` erased and `f` inserted; the coercion decides it.
  have hcoe : (↑(insert f (hC.toFinset.erase e)) : Set α) = insert f (C \ {e}) := by
    ext x
    simp only [Finset.coe_insert, Finset.coe_erase, Set.mem_insert_iff, Set.mem_sdiff,
      Set.mem_singleton_iff, Finset.mem_coe, hC.mem_toFinset]
  have htofin : hE.toFinset = insert f (hC.toFinset.erase e) :=
    Finset.coe_inj.mp (by rw [hE.coe_toFinset, hcoe])
  have he' : e ∈ hC.toFinset := hC.mem_toFinset.2 he
  have hf' : f ∉ hC.toFinset := fun h => hf (hC.mem_toFinset.1 h)
  -- the same erasure, seen from the other side: dropping one term subtracts it
  have hsplit : (∑ x ∈ hC.toFinset, w x) = (∑ x ∈ hC.toFinset.erase e, w x) + w e := by
    rw [← Finset.sum_erase_add _ _ he']
  show (∑ x ∈ hE.toFinset, w x) = (∑ x ∈ hC.toFinset, w x) - w e + w f
  rw [htofin, Finset.sum_insert (by simp only [Finset.mem_erase]; exact fun h => hf' h.2),
    hsplit]
  ring

/-- **The exchange condition is necessary.**

If `B` has maximum weight among all bases, then no single exchange improves it: for every
`e ∈ B` and `f ∉ B` such that `insert f (B \ {e})` is again a base, `w f ≤ w e`.

This is the converse of `isMaxWeight_of_exchange`, and unlike it, it is *proved*. Note that the
proof needs no exchange axiom at all — only `weight_insert_sdiff` and the maximality of `B`.
That asymmetry is the finding of rep 9: the easy direction is a sum identity, the hard
direction is a combinatorial theorem (see the docstring of `isMaxWeight_of_exchange`). -/
theorem exchange_of_isMaxWeight (M : Matroid α) [M.Finite] (w : α → ℝ)
    (B : {B // M.IsBase B})
    (hmax : ∀ B' : {B // M.IsBase B}, baseWeight M w B' ≤ baseWeight M w B) :
    ∀ e ∈ B.1, ∀ f, f ∉ B.1 → M.IsBase (insert f (B.1 \ {e})) → w f ≤ w e := by
  intro e he f hf hB'
  -- the swapped set is a base, so it cannot be heavier; the sum identity turns that into `w f ≤ w e`
  have hle : weight w hB'.finite ≤ weight w B.2.finite :=
    hmax ⟨insert f (B.1 \ {e}), hB'⟩
  have hw := weight_insert_sdiff w B.2.finite he hf hB'.finite
  linarith

/-- **Sufficiency holds once symmetric exchange is granted.**

`isMaxWeight_of_exchange` is the statement that the exchange condition implies global
optimality. Rep 9 could not prove it and instead identified *exactly* what was missing: a
hypothesis `hsymm` saying that for bases `A, C` and `a ∈ A \ C` there is `b ∈ C \ A` such that
**both** `A - a + b` and `C - b + a` are bases. Rep 10 proved `hsymm` (as
`StatementGym.exists_symmExchange`), so this theorem is now a reduction that has been completed,
not a conditional restatement.

Mathlib's `IsBase.exchange` supplies only one half — `A - a + b` is a base for some `b` — with
`b` chosen existentially as a function of `a`. The argument below needs the *same* `b` to work
in both directions, because the two halves play different roles: `C - b + a` is the improving
exchange that contradicts the hypothesis at `B`, while `A - a + b` is the base that is still
optimal and closer to `B`. Without the second half, the only case reachable is the one where
the heaviest element of the symmetric difference happens to lie in `B`; when it lies in `B₀`,
every available exchange makes the base *lighter* and no contradiction follows. This is why the
pairwise-distinct-weights shortcut promised in rep 8 does not work either (recorded there as
`Unverified`; rep 9 falsified it).

The proof is an induction on `(B₀ \ B).ncard`: each step swaps one element of `B₀ \ B` for one
of `B \ B₀`, which keeps the weight from dropping and strictly reduces the measure. -/
theorem isMaxWeight_of_symmExchange (M : Matroid α) [M.Finite] (w : α → ℝ)
    (hsymm : ∀ ⦃A C : Set α⦄, M.IsBase A → M.IsBase C → ∀ a ∈ A \ C,
      ∃ b ∈ C \ A, M.IsBase (insert a (C \ {b})) ∧ M.IsBase (insert b (A \ {a})))
    (B : {B // M.IsBase B})
    (h : ∀ e ∈ B.1, ∀ f, f ∉ B.1 → M.IsBase (insert f (B.1 \ {e})) → w f ≤ w e) :
    ∀ B' : {B // M.IsBase B}, baseWeight M w B' ≤ baseWeight M w B := by
  -- Key claim: no base is heavier than `B`, by induction on how far it is from `B`.
  have key : ∀ n : ℕ, ∀ (B₀ : Set α) (hB₀ : M.IsBase B₀), (B₀ \ B.1).ncard ≤ n →
      weight w hB₀.finite ≤ weight w B.2.finite := by
    intro n
    induction n with
    | zero =>
      -- measure zero means `B₀ ⊆ B`, and two bases with one inside the other are equal
      intro B₀ hB₀ hle
      have hfin : (B₀ \ B.1).Finite := hB₀.finite.subset Set.sdiff_subset
      have hempty : B₀ \ B.1 = ∅ := (Set.ncard_eq_zero hfin).1 (by omega)
      have hsub : B₀ ⊆ B.1 := Set.sdiff_eq_empty.1 hempty
      have heq : B₀ = B.1 := hB₀.eq_of_subset_isBase B.2 hsub
      subst heq
      exact le_of_eq (weight_congr w _ _)
    | succ n ih =>
      intro B₀ hB₀ hle
      by_cases hsub : B₀ \ B.1 = ∅
      · have hsub' : B₀ ⊆ B.1 := Set.sdiff_eq_empty.1 hsub
        have heq : B₀ = B.1 := hB₀.eq_of_subset_isBase B.2 hsub'
        subst heq
        exact le_of_eq (weight_congr w _ _)
      · obtain ⟨a, ha⟩ := Set.nonempty_iff_ne_empty.2 hsub
        obtain ⟨b, hb, hbase₁, hbase₂⟩ := hsymm hB₀ B.2 a ha
        by_cases hlt : w b < w a
        · -- `w b < w a`: the exchange `B - b + a` is a base heavier than `B`
          exact absurd (h b hb.1 a ha.2 hbase₁) (not_le.2 hlt)
        · -- `w a ≤ w b`: `B₀ - a + b` is still optimal and one element closer to `B`
          have hle' : w a ≤ w b := not_lt.1 hlt
          have hw : weight w hbase₂.finite = weight w hB₀.finite - w a + w b :=
            weight_insert_sdiff w hB₀.finite ha.1 hb.2 hbase₂.finite
          have hn : ((insert b (B₀ \ {a})) \ B.1).ncard ≤ n := by
            have hset : insert b (B₀ \ {a}) \ B.1 = (B₀ \ B.1) \ {a} := by
              ext x
              simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
              constructor
              · rintro ⟨h1 | ⟨hx, hne⟩, hxB⟩
                · exact absurd (h1.symm ▸ hb.1) hxB
                · exact ⟨⟨hx, hxB⟩, hne⟩
              · rintro ⟨⟨hx, hxB⟩, hne⟩
                exact ⟨Or.inr ⟨hx, hne⟩, hxB⟩
            rw [hset, Set.ncard_sdiff_singleton_of_mem ha]
            omega
          have := ih (insert b (B₀ \ {a})) hbase₂ hn
          linarith
  intro B'
  exact key _ B'.1 B'.2 le_rfl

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

Rep 7 guessed that discharging this would "go through the base-exchange axiom directly". That
guess is wrong — and so is the rep-8 follow-up (pairwise distinct weights). Both fail the same
way, and rep 9 pinned it down: `M.IsBase.exchange` is **one-directional**. From
`e ∈ B₁ \ B₂` it yields `y ∈ B₂ \ B₁` with `insert y (B₁ \ {e})` a base — the element *added*
comes from the first base, the element *removed* is chosen existentially from the second. The
argument needs both directions for the *same* pair `{e, f}`: an improving base
`insert f (B \ {e})` to contradict the hypothesis, and a base `insert e (B' \ {f})` that stays
optimal while moving closer to `B`.

- **Distinct weights do not help.** Let `z` be the heaviest element of `B Δ B'` with `B'`
  optimal. If `z ∈ B \ B'`, exchanging `z` into `B` does contradict the hypothesis — that half
  works. But if `z ∈ B' \ B`, the only available exchange replaces `z` by a strictly *lighter*
  element, producing a base strictly lighter than `B'`: nothing is contradicted. So the
  `Unverified` shortcut recorded here in rep 8 is false, not merely unproved.
- Ties break even the working half: `w y = w z` is compatible with both "`z` is heaviest" and
  the hypothesis.

What does close the gap is the **symmetric exchange theorem** (Brualdi): for bases `A, C` and
`a ∈ A \ C` there is `b ∈ C \ A` with **both** `A - a + b` and `C - b + a` bases. It is absent
from Mathlib — `grep -rn "Brualdi\|symmetric exchange" Mathlib/` is empty, and nothing under
`Mathlib/Combinatorics/Matroid/` builds a base by inserting in both directions for one pair.
`isMaxWeight_of_symmExchange` above takes exactly that statement as a hypothesis and
proves this theorem from it in one induction; `exchange_of_isMaxWeight` proves the converse
direction
outright. So rep 9's reading was that this `sorry` is not a missing three-line `simp` but
one missing theorem, named.

Rep 10 then proved that theorem (`SymmExchange.exists_symmExchange`, 59 lines of statement and
proof, no finiteness).
The `sorry` below is now discharged by applying `isMaxWeight_of_symmExchange` to it, so the
naming was not a way of deferring the work — it was the whole remaining work. -/
theorem isMaxWeight_of_exchange (M : Matroid α) [M.Finite] (w : α → ℝ)
    (B : {B // M.IsBase B})
    (h : ∀ e ∈ B.1, ∀ f, f ∉ B.1 → M.IsBase (insert f (B.1 \ {e})) → w f ≤ w e) :
    ∀ B' : {B // M.IsBase B}, baseWeight M w B' ≤ baseWeight M w B :=
  -- rep 10 supplies the missing hypothesis; rep 9's induction does the rest
  isMaxWeight_of_symmExchange M w
    (fun {A C} hA hC a ha => exists_symmExchange (A := A) (C := C) (a := a) hA hC ha) B h

end StatementGym
