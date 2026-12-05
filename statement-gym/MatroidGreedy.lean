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
`greedy_indep`, `greedy_subset_ground`. Rep 6 proved `greedy_isBase`, which is the first
theorem here whose proof needed a mathematical idea rather than a coercion: greedy returns a
base *because* an element that fails the independence test lies in the closure of the state
that rejected it, and the state never shrinks. That argument forced the closure API into the
development, which is the difference between stating "greedy returns a base" and knowing why
it is true. `greedy_maxWeight` is still `sorry`.
-/
import MatroidWeightFinite
import Mathlib.Combinatorics.Matroid.Closure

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

/-! ### Three facts about `greedyStep`, stated apart from `foldl`

`greedy_isBase` needs exactly three things from the step function, and none of them mentions
`foldl`. Stating them separately is not tidiness: `greedyStep`'s body is an `ite`, and in the
statements below that `ite` would sit *inside* the argument of `foldl`, where `unfold` +
`split_ifs` rewrites the fold function as well as the state. Keeping the case split inside
these three lemmas confines the unfolding to a position where it is harmless. -/

/-- The step adds the element when independence survives.

`split_ifs` alone suffices: the hypothesis `h` in context discharges the branch where the
test fails, so the case analysis collapses to a single goal. Naming the branch hypothesis
would produce an unused-name warning and a bullet with no goal — a small reminder that
`split_ifs` reads the local context. -/
lemma greedyStep_pos (M : Matroid α) (s : Finset α) (e : α)
    (h : M.Indep (↑(insert e s) : Set α)) : greedyStep M s e = insert e s := by
  unfold greedyStep
  split_ifs
  rfl

/-- The step leaves the state alone when independence would break. Same collapse as above,
with `h : ¬ …` closing the positive branch. -/
lemma greedyStep_neg (M : Matroid α) (s : Finset α) (e : α)
    (h : ¬ M.Indep (↑(insert e s) : Set α)) : greedyStep M s e = s := by
  unfold greedyStep
  split_ifs
  rfl

/-- The state never shrinks. This is the property that lets the closure of the final state
absorb the closure of every intermediate state — without it, an element that was in the
closure of an early state could be forgotten by a later one. -/
lemma greedyStep_subset (M : Matroid α) (s : Finset α) (e : α) :
    s ⊆ greedyStep M s e := by
  by_cases h : M.Indep (↑(insert e s) : Set α)
  · rw [greedyStep_pos M s e h]
    exact Finset.subset_insert e s
  · rw [greedyStep_neg M s e h]

/-- The step preserves independence. -/
lemma greedyStep_indep (M : Matroid α) (s : Finset α) (e : α)
    (hs : M.Indep (↑s : Set α)) : M.Indep (↑(greedyStep M s e) : Set α) := by
  by_cases h : M.Indep (↑(insert e s) : Set α)
  · rw [greedyStep_pos M s e h]; exact h
  · rw [greedyStep_neg M s e h]; exact hs

/-- **The step never loses track of a ground element.** After reading `e`, either `e` is in
the state, or the state already spanned it — in both cases `e` lies in the closure of the
new state.

This is the load-bearing lemma of `greedy_isBase`. In the second case, `insert e s` being
dependent while `s` is independent is exactly the statement that `e` is in the closure of
`s` (`Indep.mem_closure_iff`, `Closure.lean:367`); that is where "greedy returns a base"
comes from, and it is why the proof needs the closure API rather than only `Indep`. -/
lemma greedyStep_mem_closure (M : Matroid α) (s : Finset α) (e : α)
    (hs : M.Indep (↑s : Set α)) (he : e ∈ M.E) :
    e ∈ M.closure (↑(greedyStep M s e) : Set α) := by
  have hins : (↑(insert e s) : Set α) ⊆ M.E := by
    intro x hx
    simp only [Finset.mem_coe, Finset.mem_insert] at hx
    rcases hx with rfl | hx
    · exact he
    · exact hs.subset_ground hx
  by_cases h : M.Indep (↑(insert e s) : Set α)
  · rw [greedyStep_pos M s e h]
    exact M.mem_closure_of_mem (by simp) hins
  · rw [greedyStep_neg M s e h]
    have hdep : M.Dep (insert e (↑s : Set α)) :=
      ⟨by simpa using h, by simpa using hins⟩
    exact hs.mem_closure_iff.2 (Or.inl hdep)

omit [DecidableEq α] in
/-- **Suffix invariant for a scan that is monotone, independence-preserving, and keeps what
it reads in view.**

If a step function (a) preserves independence, (b) never shrinks the state, and (c) puts the
element it just read into the closure of the new state, then after scanning a list, the
closure of the final state contains the initial state and every ground element that occurred
in the list.

Both halves of the conclusion are needed by `greedy_isBase`, and both fall out of the same
induction — stating them separately would duplicate the proof. The `∀ s` is mandatory for
the same reason as in `indep_foldl`: the induction hypothesis is applied at `f s a`.

Note what the statement does *not* say: nothing here needs `M` to be finite, and nothing
needs the list to be sorted. `greedy_isBase` inherits both omissions, which is the machine
check on the prose claim in its docstring.

The `omit` below is the linter's finding, not a stylistic choice: this induction never
touches `Finset.insert`, so `[DecidableEq α]` is not needed. `greedyStep` needs it (its
state is a `Finset` and the branch inserts), but the *generic* fold does not — so the
dependency is a property of the fold function, not of folding. -/
theorem foldl_closure (M : Matroid α) {f : Finset α → α → Finset α}
    (hstep_indep : ∀ (s : Finset α) (e : α),
      M.Indep (↑s : Set α) → M.Indep (↑(f s e) : Set α))
    (hstep_subset : ∀ (s : Finset α) (e : α), s ⊆ f s e)
    (hstep_mem : ∀ (s : Finset α) (e : α), M.Indep (↑s : Set α) → e ∈ M.E →
      e ∈ M.closure (↑(f s e) : Set α)) :
    ∀ (l : List α) (s : Finset α), M.Indep (↑s : Set α) →
      (↑s : Set α) ⊆ M.closure (↑(l.foldl f s) : Set α) ∧
      ∀ e ∈ l, e ∈ M.E → e ∈ M.closure (↑(l.foldl f s) : Set α) := by
  intro l
  induction l with
  | nil =>
    intro s hs
    exact ⟨fun x hx => M.mem_closure_of_mem hx hs.subset_ground, by simp⟩
  | cons a l ih =>
    intro s hs
    simp only [List.foldl_cons]
    obtain ⟨hsub, hmem⟩ := ih (f s a) (hstep_indep s a hs)
    refine ⟨fun x hx => hsub (hstep_subset s a hx), ?_⟩
    intro e hel heE
    rcases List.mem_cons.1 hel with rfl | hel
    · -- `rfl` rewrote `e` to `a` and then eliminated `a`; only `e` survives here
      exact M.closure_subset_closure_of_subset_closure hsub (hstep_mem s e hs heE)
    · exact hmem e hel heE

/-- **Greedy produces a base**, for any order of the ground elements.

Only coverage is needed (`hcover`: every ground element occurs in `l`, repetitions
allowed). Two hypotheses that look natural are deliberately absent:

* `hsorted`. Without it the result is still a base, only not necessarily an optimal one.
  Copying the hypothesis list of the optimality theorem into this one is the usual
  reflex, and it silently claims less than the theorem can support.
* `[M.Finite]`. `hcover` already forces `M.E` to be finite, because `l` is. The finiteness
  that rep 2 needed in order to *weigh* a base is not needed to say that greedy returns
  one — a reminder that hypotheses attached to a definition do not automatically belong to
  every theorem about it.

Proved (rep 6), via `Indep.isBase_iff_ground_subset_closure` (`Closure.lean:457`):
independence plus `M.E ⊆ M.closure ↑(greedy M l)`. The second half is `foldl_closure`, whose
three step hypotheses are exactly `greedyStep_indep`, `greedyStep_subset` and
`greedyStep_mem_closure`. Two things about this route are worth recording.

First, it is the first proof in the gym that needed a mathematical idea rather than a
coercion. "Greedy returns a base" holds because an element that fails the independence test
lies in the closure of the state that rejected it, and the state never shrinks — so the
closure of the final state contains every ground element, whether it was accepted or
rejected. A maximality argument would reach the same conclusion; the closure formulation
reaches it without needing the ground set to be finite.

Second, the proof *settles* the absent-hypotheses claim above by machine rather than by
prose: `foldl_closure` carries no finiteness assumption and no sortedness assumption, and
`greedy_isBase` inherits both omissions from it. The `omit [DecidableEq α]` on
`foldl_closure` is the linter's independent confirmation that only `greedyStep`'s
`Finset.insert` needs decidability — the requirement belongs to the step function, not to
folding. -/
theorem greedy_isBase (M : Matroid α) (l : List α) (hcover : ∀ e ∈ M.E, e ∈ l) :
    M.IsBase (↑(greedy M l) : Set α) := by
  have hI := greedy_indep M l
  refine hI.isBase_iff_ground_subset_closure.2 ?_
  intro e he
  have h := (foldl_closure M (f := greedyStep M)
    (fun s e hs => greedyStep_indep M s e hs)
    (fun s e => greedyStep_subset M s e)
    (fun s e hs he => greedyStep_mem_closure M s e hs he)
    l ∅ (by simp)).2
  simpa [greedy] using h e (hcover e he) he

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
first.

## Proof route (planned, **not attempted** — nothing below is verified)

The invariant has to be about *prefixes*, because greedy's decisions are local in the sorted
order. Write `L k` for the first `k` entries of `l` and `S k` for the state after `k` steps.
Claim: `S k` is a maximum-weight base of the restriction `M ↾ L k`. Then `k = l.length` gives
the theorem, since `L (l.length) ⊇ M.E`.

The step case splits on whether `S k ∪ {l[k]}` is independent.

* If it is, then `r (L (k+1)) = r (L k) + 1` and no base of `M ↾ L (k+1)` can avoid `l[k]` —
  avoiding it would make it an independent set of `L k` larger than its rank. So every
  competitor contains `l[k]`, and removing that element lands in `M ↾ L k`, where `S k` is
  optimal by hypothesis.
* If it is not, then `r` does not grow. A competitor `T` containing `l[k]` must be repaired
  by exchange: `T \ {l[k]}` is independent in `L k` with one element fewer than `S k`, so
  some `f ∈ S k` restores independence. The exchange loses `w (l[k])` and gains `w f`, and
  `w (l[k]) ≤ w f` holds *because `f` occurs earlier in the sorted list* — this is the only
  place where `hsorted` is used, and it is why the hypothesis cannot be dropped.

API check (done at rep 6 — names verified, nothing beyond that):

* `M ↾ R` with `restrict_indep_iff : (M ↾ R).Indep I ↔ M.Indep I ∧ I ⊆ R`
  (`Minor/Restrict.lean:127`): the restriction is available.
* `Pairwise.rel_get_of_lt` (`Data/List/Pairwise.lean:141`) gives, for `a < b : Fin l.length`,
  `R (l.get a) (l.get b)`. With `R a b := w b ≤ w a` that reads `w (l.get b) ≤ w (l.get a)` —
  exactly the load-bearing comparison, so the route does not need a lexicographic-domination
  argument after all.
* Prefix states need no new definition. `List.foldl_append` together with
  `List.take_append_drop` give

  `greedy M l = (l.drop k).foldl (greedyStep M) (greedy M (l.take k))`

  so `greedy M (l.take k)` *is* the state after `k` steps, and the induction over `k` can be
  phrased entirely in `take`/`drop` terms. Also checked: `List.take_succ_cons` (to peel one
  element off a prefix) and `List.drop_eq_nil_of_le` (to close the case `l.length ≤ k`).
* Still not checked: the rank bookkeeping — comparing `r (L (k+1))` with `r (L k)` — and
  which exchange lemma performs the repair in the dependent case (`IsBase.exists_insert_of_ssubset`
  at `Basic.lean:726` looks close, but its exact shape was not read). That is the remaining
  unknown, and it is a matroid-theory unknown rather than a Lean one. -/
theorem greedy_maxWeight (M : Matroid α) [M.Finite] (w : α → ℝ) (l : List α)
    (hcover : ∀ e ∈ M.E, e ∈ l) (hsorted : l.Pairwise (fun a b => w b ≤ w a))
    (hB : M.IsBase (↑(greedy M l) : Set α)) :
    ∀ B' : {B // M.IsBase B}, baseWeight M w B' ≤ baseWeight M w ⟨_, hB⟩ := by
  sorry

end StatementGym
