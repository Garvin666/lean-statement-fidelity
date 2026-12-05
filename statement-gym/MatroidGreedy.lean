/-
statement-gym · rep 3 — the greedy algorithm, stated

Reps 1 and 2 stated two thirds of the greedy theorem: a maximum-weight base exists
(`exists_isBase_maxWeight`), and single-exchange optimality implies global optimality
(`isMaxWeight_of_exchange`). Neither of them *defines the algorithm*. Rep 3 does.

The gap being closed is not a proof gap but a statement gap. "Greedy is optimal" is a
sentence about a program; a development that only proves the existence of an optimal base
has not yet said anything about that program, however green its build. That is the same
failure mode the audit repository looks for in other people's work, met here from the
inside — which is the reason the gym exists.

Design decisions, and what each costs:

  * `greedyStep` adds `e` when `s ∪ {e}` is independent. `M.Indep` is a proposition, not a
    decidable predicate, so the branch is classical. The definition is therefore
    `noncomputable`: that marks "decided by excluded middle", not "cannot be run".
  * `greedy` folds that step over a list, and the *sortedness of the list is a hypothesis
    of the theorem*, not part of the definition. Sorting inside the definition would need
    `Finset.sort`, whose instance arguments `[IsTrans] [Std.Antisymm] [Std.Total]` cannot be
    met by `fun a b => w b ≤ w a`: antisymmetry fails whenever two elements have equal
    weight, and repairing it needs a tie-break, i.e. an order on `α` that the mathematics
    does not ask for. Keeping the list as a parameter moves the whole issue into a
    hypothesis that says exactly what is needed: `l.Pairwise (fun a b => w b ≤ w a)`.
  * `[DecidableEq α]` is required by `Finset.insert`. It carries no mathematical content;
    it is the price of using `Finset` as the state. Whether it can be dropped is rep 4.

Measured on mathlib @ d13f23b7, Lean v4.34.1.

Rep 5 (same day) proved three of the declarations below in place — `indep_foldl`,
`greedy_indep`, `greedy_subset_ground`. The statement-only phase of the gym is over for
those three; `greedy_isBase` and `greedy_maxWeight` are still `sorry`.
-/
import MatroidWeightFinite

open scoped BigOperators

namespace StatementGym

variable {α : Type*} [DecidableEq α]

/-- One step of the greedy algorithm: add `e` to `s` when the result stays independent.

Stated on `Finset α` rather than `Set α` because the state has to be finite and decidable
to be folded; `↑(insert e s) : Set α` is how the independence test sees it. -/
noncomputable def greedyStep (M : Matroid α) (s : Finset α) (e : α) : Finset α := by
  classical
  exact if M.Indep (↑(insert e s) : Set α) then insert e s else s

/-- The greedy algorithm on a list: fold `greedyStep` from the empty set.

The list is expected to hold the ground elements in nonincreasing weight order, but that
expectation is not enforced here — it is a hypothesis of the theorems below, where it can
be read and questioned. -/
noncomputable def greedy (M : Matroid α) (l : List α) : Finset α :=
  l.foldl (greedyStep M) ∅

/-- Any fold of `greedyStep` that starts from an independent state stays independent.

This is the induction behind `greedy_indep`, and it has to be stated in this generalised
form: the starting state `s` is universally quantified, because the induction hypothesis is
applied at `s = insert e s`, not at `∅`. Stating it only for `∅` would leave the hypothesis
too weak to use — the usual way a first proof attempt about `foldl` gets stuck. -/
theorem indep_foldl (M : Matroid α) (l : List α) :
    ∀ s : Finset α, M.Indep (↑s : Set α) → M.Indep (↑(l.foldl (greedyStep M) s) : Set α) := by
  induction l with
  | nil => intro s hs; simpa using hs
  | cons e l ih =>
    intro s hs
    simp only [List.foldl_cons]
    apply ih
    unfold greedyStep
    split_ifs with h
    · exact h
    · exact hs

/-- **The greedy set is independent**, for every list and every matroid: the step only adds
an element when independence is preserved, and `∅` is independent.

Proved (rep 5), not `sorry`. Note the `by simpa using M.empty_indep` in the proof: the empty
*`Finset`* coerced to a `Set` is not definitionally the empty set, so `M.empty_indep` does not
apply to `↑(∅ : Finset α)` directly. A one-line coercion, but it is exactly the kind of thing
that never appears in a statement and always appears in a proof. -/
theorem greedy_indep (M : Matroid α) (l : List α) : M.Indep (↑(greedy M l) : Set α) := by
  simpa [greedy] using indep_foldl M l ∅ (by simp)

/-- **The greedy set stays inside the ground set** — with no hypothesis on the list.

An earlier draft carried `hl : ∀ e ∈ l, e ∈ M.E`. It was superfluous: independence implies
containment in the ground set (`Indep.subset_ground`, `Basic.lean:554`), so an element
outside `M.E` fails the test and is never added. The theorem is a direct corollary of
`greedy_indep`. A hypothesis that cannot fail reads as reassurance and is really noise —
the same over-specification that `greedy_isBase` below refuses for `hsorted`.

Proved (rep 5), in one line: `(greedy_indep M l).subset_ground`. The single line is the
evidence that the discarded hypothesis was doing no work — an argument in prose could not
have settled it. -/
theorem greedy_subset_ground (M : Matroid α) (l : List α) :
    (↑(greedy M l) : Set α) ⊆ M.E := by
  exact (greedy_indep M l).subset_ground

/-- **Greedy produces a base**, for any order of the ground elements.

Only coverage is needed (`hcover`: every ground element occurs in `l`, repetitions
allowed). Two hypotheses that look natural are deliberately absent:

* `hsorted`. Without it the result is still a base, only not necessarily an optimal one.
  Copying the hypothesis list of the optimality theorem into this one is the usual
  reflex, and it silently claims less than the theorem can support.
* `[M.Finite]`. `hcover` already forces `M.E` to be finite, because `l` is. The finiteness
  that rep 2 needed in order to *weigh* a base is not needed to say that greedy returns
  one — a reminder that hypotheses attached to a definition do not automatically belong to
  every theorem about it. -/
theorem greedy_isBase (M : Matroid α) (l : List α) (hcover : ∀ e ∈ M.E, e ∈ l) :
    M.IsBase (↑(greedy M l) : Set α) := by
  sorry

/-- **Greedy is optimal**: the weight of its output is at least the weight of any base.

`hB` is the conclusion of `greedy_isBase`, passed explicitly so that this statement can be
read — and attacked — without the previous theorem in scope.

Deliberately **not** stated: that the greedy set is of maximum weight among all *independent*
sets. That looks like a harmless strengthening and is false with negative weights — take the
uniform matroid of rank 1 on `{a, b}` with `w a = w b = -1`: greedy returns a base of
weight -1, while `∅` is independent with weight 0. All bases of a finite matroid have the
same cardinality, and that is exactly what makes the base version true for arbitrary
weights.

Writing the stronger version down would have produced a theorem that is false and a `sorry`
that nobody can discharge. Catching it here, before it is stated, is the gym working as
intended: the audit question "is this the right statement?" applies to one's own drafts
first. -/
theorem greedy_maxWeight (M : Matroid α) [M.Finite] (w : α → ℝ) (l : List α)
    (hcover : ∀ e ∈ M.E, e ∈ l) (hsorted : l.Pairwise (fun a b => w b ≤ w a))
    (hB : M.IsBase (↑(greedy M l) : Set α)) :
    ∀ B' : {B // M.IsBase B}, baseWeight M w B' ≤ baseWeight M w ⟨_, hB⟩ := by
  sorry

end StatementGym
