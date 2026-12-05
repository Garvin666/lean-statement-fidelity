/-
statement-gym · rep 11 — is `[M.Finite]` doing mathematical work?

Rep 10 ended with a sentence that was asserted, not checked:

> the `[M.Finite]` in `isMaxWeight_of_exchange` is a hypothesis of `weight` (a sum over a
> `Finset`), not of the combinatorics

That is exactly the kind of claim this repository audits other developments for making in a
docstring. So rep 11 checks it the only way a claim of this shape can be checked: delete the
hypothesis and see whether the proof survives.

`weight` asks for `B.Finite` on the *base*, and `IsBase.finite [M.RankFinite]`
(`Mathlib/Combinatorics/Matroid/Basic.lean:443`) supplies it from base-finiteness alone. So the
right question is not "does the theorem need `[M.Finite]`" but "does it need anything beyond
`[M.RankFinite]`". Answer, below: no. Both directions of rep 9/10 port verbatim, with one
substitution — `baseWeight M w B` becomes `weight w B.2.finite`, which is the same term by
definition anyway.

What the port cost is the finding: **zero new ideas, zero new lemmas.** The proof never touched
`M.E`; it only ever summed over bases. That is a stronger statement than a transfer argument
through `M ↾ (B ∪ B')` would have given, because it shows the existing proof text already had
the weaker hypothesis in it.

The relaxation is strict, and that too is checked rather than argued
(`rankFinite_not_imp_finite`): `loopyOn univ` on an infinite type has ground set `univ` and the
single base `∅`, so it is `RankFinite` and not `Finite`.

The same relaxation is *not* available for `exists_isBase_maxWeight` (rep 2/rep 8), and the
reason is instructive: there `[M.Finite]` is not typing the objective but bounding the candidate
set, because the proof takes a maximum with `Finset.exists_max_image`. Under `[M.RankFinite]`
there may be infinitely many bases and the maximum need not be attained — a rank-one uniform
matroid on an infinite ground set with weights approaching `1` from below has no heaviest base.

That was **Unverified** when this rep closed, which is exactly the label this repository audits
other developments for. Rep 12 removed the label: `MatroidWeightCounterexample.lean` builds the
matroid (`uniformOne`) and the weight (`rampWeight`), and
`exists_isBase_maxWeight_rankFinite_fails` proves the `[M.RankFinite]` version false.

Measured on mathlib @ d13f23b7, Lean v4.34.1.
-/
import MatroidWeightFinite
import Mathlib.Combinatorics.Matroid.Constructions

open scoped BigOperators

namespace StatementGym

variable {α : Type*}

/-- **`[M.Finite]` is strictly stronger than `[M.RankFinite]`.**

Without this, "we relaxed the hypothesis" would be an unbacked claim: the two classes could
coincide. They do not — `loopyOn univ` has one base, `∅`, on an infinite ground set. -/
theorem rankFinite_not_imp_finite [Infinite α] :
    ∃ M : Matroid α, M.RankFinite ∧ ¬ M.Finite :=
  ⟨Matroid.loopyOn Set.univ, inferInstance, by
    intro h
    exact Set.infinite_univ (by simpa using h.ground_finite)⟩

/-- **The exchange condition is necessary** (rank-finite form).

Same proof as `exchange_of_isMaxWeight`: the sum identity plus maximality, no exchange axiom.
`hmax` now speaks `weight w B.2.finite` instead of `baseWeight M w B`, because `baseWeight`
carries `[M.Finite]` in its signature. The two are definitionally equal. -/
theorem exchange_of_isMaxWeight_rankFinite (M : Matroid α) [M.RankFinite] (w : α → ℝ)
    (B : {B // M.IsBase B})
    (hmax : ∀ B' : {B // M.IsBase B}, weight w B'.2.finite ≤ weight w B.2.finite) :
    ∀ e ∈ B.1, ∀ f, f ∉ B.1 → M.IsBase (insert f (B.1 \ {e})) → w f ≤ w e := by
  intro e he f hf hB'
  have hle : weight w hB'.finite ≤ weight w B.2.finite := hmax ⟨insert f (B.1 \ {e}), hB'⟩
  have hw := weight_insert_sdiff w B.2.finite he hf hB'.finite
  linarith

/-- **Sufficiency holds once symmetric exchange is granted** (rank-finite form).

Line-for-line rep 9's induction. The only edits are the hypothesis `[M.Finite] → [M.RankFinite]`
and the two `baseWeight` occurrences, which become `weight w _`. If the proof had used the
finiteness of `M.E` anywhere — a candidate set, an enumeration, a `toFinset` of the ground set —
it would break here. It does not. -/
theorem isMaxWeight_of_symmExchange_rankFinite (M : Matroid α) [M.RankFinite] (w : α → ℝ)
    (hsymm : ∀ ⦃A C : Set α⦄, M.IsBase A → M.IsBase C → ∀ a ∈ A \ C,
      ∃ b ∈ C \ A, M.IsBase (insert a (C \ {b})) ∧ M.IsBase (insert b (A \ {a})))
    (B : {B // M.IsBase B})
    (h : ∀ e ∈ B.1, ∀ f, f ∉ B.1 → M.IsBase (insert f (B.1 \ {e})) → w f ≤ w e) :
    ∀ B' : {B // M.IsBase B}, weight w B'.2.finite ≤ weight w B.2.finite := by
  have key : ∀ n : ℕ, ∀ (B₀ : Set α) (hB₀ : M.IsBase B₀), (B₀ \ B.1).ncard ≤ n →
      weight w hB₀.finite ≤ weight w B.2.finite := by
    intro n
    induction n with
    | zero =>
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
        · exact absurd (h b hb.1 a ha.2 hbase₁) (not_le.2 hlt)
        · have hle' : w a ≤ w b := not_lt.1 hlt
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

/-- **Single-exchange optimality is global optimality** (rank-finite form).

This is `isMaxWeight_of_exchange` with `[M.Finite]` replaced by `[M.RankFinite]`, and it is the
rep's answer: the ground set's finiteness was never used. `exists_symmExchange` (rep 10) closes
the same gap here, since it carries no finiteness at all and thus survives the relaxation. -/
theorem isMaxWeight_of_exchange_rankFinite (M : Matroid α) [M.RankFinite] (w : α → ℝ)
    (B : {B // M.IsBase B})
    (h : ∀ e ∈ B.1, ∀ f, f ∉ B.1 → M.IsBase (insert f (B.1 \ {e})) → w f ≤ w e) :
    ∀ B' : {B // M.IsBase B}, weight w B'.2.finite ≤ weight w B.2.finite :=
  isMaxWeight_of_symmExchange_rankFinite M w
    (fun {A C} hA hC a ha => exists_symmExchange (A := A) (C := C) (a := a) hA hC ha) B h

end StatementGym
