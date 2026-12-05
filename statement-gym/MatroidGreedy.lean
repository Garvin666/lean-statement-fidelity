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
declaration here whose proof needed a mathematical idea rather than a coercion: greedy returns
a base *because* an element that fails the independence test lies in the closure of the state
that rejected it, and the state never shrinks. That argument forced the closure API into the
development, which is the difference between stating "greedy returns a base" and knowing why
it is true.

Rep 7 proved `greedy_maxWeight`. **Nothing in this file is `sorry` any more.** The proof is
a prefix induction (`greedy_take_optimal`), and it needed two things beyond the statements:
that the greedy state at every prefix is a base of the restriction to that prefix
(`greedy_take_isBase`), and that all bases of a matroid have the same cardinality. Notably
it does *not* go through `MatroidWeightFinite.isMaxWeight_of_exchange` — see the note in
that file.
-/
import MatroidWeightFinite
import Mathlib.Combinatorics.Matroid.Closure
import Mathlib.Combinatorics.Matroid.Minor.Restrict
import Mathlib.Tactic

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

/-! ### Auxiliary lemmas for `greedy_maxWeight` -/

/-- The step never introduces an element it did not just read. -/
lemma greedyStep_subset_insert (M : Matroid α) (s : Finset α) (e : α) :
    greedyStep M s e ⊆ insert e s := by
  by_cases h : M.Indep (↑(insert e s) : Set α)
  · rw [greedyStep_pos M s e h]
  · rw [greedyStep_neg M s e h]
    exact Finset.subset_insert e s

/-- A fold whose every step only adds the element it just read stays inside
`initial ∪ list`. -/
lemma foldl_subset_of_step {f : Finset α → α → Finset α}
    (hf : ∀ s e, f s e ⊆ insert e s) :
    ∀ (l : List α) (s : Finset α) (a : α), a ∈ l.foldl f s → a ∈ s ∨ a ∈ l := by
  intro l
  induction l with
  | nil => intro s a ha; exact Or.inl (by simpa using ha)
  | cons b l ih =>
    intro s a ha
    simp only [List.foldl_cons] at ha
    rcases ih (f s b) a ha with h | h
    · rcases Finset.mem_insert.1 (hf s b h) with rfl | h'
      · exact Or.inr (by simp)
      · exact Or.inl h'
    · exact Or.inr (by simp [h])

/-- The greedy state after `k` steps lives in the first `k` entries. -/
lemma greedy_take_subset (M : Matroid α) (l : List α) (k : ℕ) :
    (↑(greedy M (l.take k)) : Set α) ⊆ {a | a ∈ l.take k} := by
  intro a ha
  rcases foldl_subset_of_step (fun s e => greedyStep_subset_insert M s e) (l.take k) ∅ a ha
    with h | h
  · simp at h
  · exact h

omit [DecidableEq α] in
/-- Any independent set inside the ground set of a matroid has at most as many elements
as a base of it. -/
lemma Matroid.Indep.ncard_le_ncard_of_isBase {M : Matroid α} [M.RankFinite] {I B : Set α}
    (hI : M.Indep I) (hB : M.IsBase B) : I.ncard ≤ B.ncard := by
  obtain ⟨B', hB', hIB'⟩ := hI.exists_isBase_superset
  rw [← hB'.ncard_eq_ncard_of_isBase hB]
  exact Set.ncard_le_ncard hIB' hB'.finite

/-- **The greedy state after `k` steps is a base of the restriction to the first `k`
entries.**

`greedy_isBase` is the case `k = l.length` with the whole list; this is the same argument
run at every prefix, which is what the optimality proof needs. Maximality is where the
work is: an element of the prefix that greedy did not take lies in the closure of the
state that rejected it (`foldl_closure`), so adding it back breaks independence. -/
lemma greedy_take_isBase (M : Matroid α) (l : List α) (k : ℕ) :
    (M.restrict {a | a ∈ l.take k}).IsBase (↑(greedy M (l.take k)) : Set α) := by
  have hG := greedy_indep M (l.take k)
  have hsub := greedy_take_subset M l k
  have hcl := (foldl_closure M (f := greedyStep M)
    (fun s e hs => greedyStep_indep M s e hs)
    (fun s e => greedyStep_subset M s e)
    (fun s e hs he => greedyStep_mem_closure M s e hs he)
    (l.take k) ∅ (by simp)).2
  refine Matroid.Indep.isBase_of_forall_insert
    (Matroid.restrict_indep_iff.2 ⟨hG, hsub⟩) ?_
  intro e he
  rw [Matroid.restrict_ground_eq, Set.mem_sdiff] at he
  obtain ⟨heP, heG⟩ := he
  intro hcon
  have hMI : M.Indep (insert e (↑(greedy M (l.take k)) : Set α)) :=
    (Matroid.restrict_indep_iff.1 hcon).1
  by_cases heE : e ∈ M.E
  · exact (hG.notMem_closure_iff_of_notMem heG heE).2 hMI
      (by simpa [greedy] using hcl e heP heE)
  · exact heE (hMI.subset_ground (by simp))

/-! ### The optimality induction -/

/-- **Prefix invariant**: among all independent sets of the prefix that have the same
cardinality as the greedy state, the greedy state has maximum weight.

Note the shape of the cardinality hypothesis: it compares against the *greedy* state, not
against the rank of the prefix. The two agree — `greedy_take_isBase` says the greedy state
is a base of the restriction, and all bases have the same cardinality — but stating it
against the greedy state keeps the induction from needing a rank function at all. -/
theorem greedy_take_optimal (M : Matroid α) [M.Finite] (w : α → ℝ) (l : List α)
    (hsorted : l.Pairwise (fun a b => w b ≤ w a)) :
    ∀ (k : ℕ) (I : Finset α),
      (↑I : Set α) ⊆ {a | a ∈ l.take k} → M.Indep (↑I : Set α) →
      I.card = (greedy M (l.take k)).card →
      ∑ e ∈ I, w e ≤ ∑ e ∈ greedy M (l.take k), w e := by
  intro k
  induction k with
  | zero =>
    intro I hsub _ _
    have hIe : I = ∅ := by
      ext a
      exact ⟨fun ha => by
        have h := hsub (by simpa using ha)
        simp at h, fun ha => by simp at ha⟩
    rw [hIe]
    simp [greedy]
  | succ k ih =>
    intro I hsub hI hcard
    by_cases hk : k < l.length
    · obtain ⟨e, he⟩ : ∃ e, l[k]? = some e := ⟨l[k], List.getElem?_eq_getElem hk⟩
      have htake : l.take (k + 1) = l.take k ++ [e] := by
        rw [List.take_add_one, he]
        rfl
      have hfold : greedy M (l.take (k + 1)) = greedyStep M (greedy M (l.take k)) e := by
        simp only [greedy, htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hsub' : ∀ a ∈ I, a ∈ l.take k ∨ a = e := by
        intro a ha
        have h := hsub (by simpa using ha)
        rw [htake] at h
        simp only [Set.mem_ofPred_eq, List.mem_append] at h
        rcases h with h | h
        · exact Or.inl h
        · exact Or.inr (by simpa using h)
      -- `e` is the lightest element seen so far
      have hw : ∀ f ∈ l.take k, w e ≤ w f := by
        intro f hf
        have hp : (l.take k ++ [e]).Pairwise (fun a b => w b ≤ w a) := by
          rw [← htake]; exact hsorted.take
        rw [List.pairwise_append] at hp
        exact hp.2.2 f hf e (by simp)
      by_cases hacc : M.Indep (↑(insert e (greedy M (l.take k))) : Set α)
      · -- the element is accepted
        have hGk : greedy M (l.take (k + 1)) = insert e (greedy M (l.take k)) := by
          rw [hfold, greedyStep_pos M _ e hacc]
        by_cases heG : e ∈ greedy M (l.take k)
        · -- already in the state, so nothing changed
          have hPe : e ∈ l.take k := greedy_take_subset M l k (by simpa using heG)
          have hGk' : greedy M (l.take (k + 1)) = greedy M (l.take k) := by
            rw [hGk, Finset.insert_eq_self.2 heG]
          have hsubk : (↑I : Set α) ⊆ {a | a ∈ l.take k} := by
            intro a ha
            rcases hsub' a (by simpa using ha) with h | rfl
            · exact h
            · exact hPe
          rw [hGk']
          exact ih I hsubk hI (by rw [hcard, hGk'])
        · -- the element is new
          have hcins : (insert e (greedy M (l.take k))).card
              = (greedy M (l.take k)).card + 1 := Finset.card_insert_of_notMem heG
          by_cases heI : e ∈ I
          · -- the competitor also takes it: drop it from both sides
            have hI'card : (I.erase e).card = (greedy M (l.take k)).card := by
              have h1 : (I.erase e).card + 1 = I.card := Finset.card_erase_add_one heI
              have h2 : I.card = (greedy M (l.take k)).card + 1 := by
                rw [hcard, hGk, hcins]
              omega
            have hI'sub : (↑(I.erase e) : Set α) ⊆ {a | a ∈ l.take k} := by
              intro a ha
              have ha' : a ∈ I := Finset.mem_of_mem_erase (Finset.mem_coe.1 ha)
              have hae : a ≠ e := Finset.ne_of_mem_erase (Finset.mem_coe.1 ha)
              rcases hsub' a ha' with h | h
              · exact h
              · exact absurd h hae
            have hI'indep : M.Indep (↑(I.erase e) : Set α) :=
              hI.subset (by
                intro a ha
                exact Finset.mem_coe.2 (Finset.mem_of_mem_erase (Finset.mem_coe.1 ha)))
            have hIH := ih (I.erase e) hI'sub hI'indep hI'card
            have hsum : ∑ x ∈ I, w x = ∑ x ∈ I.erase e, w x + w e :=
              (Finset.sum_erase_add I w heI).symm
            rw [hsum, hGk, Finset.sum_insert heG]
            linarith
          · -- the competitor misses it: `I ⊆ P k` would have too many elements
            have hsubk : (↑I : Set α) ⊆ {a | a ∈ l.take k} := by
              intro a ha
              rcases hsub' a (by simpa using ha) with h | h
              · exact h
              · rw [h] at ha
                exact absurd (Finset.mem_coe.1 ha) heI
            have hIle := Matroid.Indep.ncard_le_ncard_of_isBase
              (M := M.restrict {a | a ∈ l.take k})
              (I := ↑I) (B := ↑(greedy M (l.take k)))
              (Matroid.restrict_indep_iff.2 ⟨hI, hsubk⟩) (greedy_take_isBase M l k)
            have h1 : I.card ≤ (greedy M (l.take k)).card := by simpa using hIle
            have h2 : I.card = (greedy M (l.take k)).card + 1 := by
              rw [hcard, hGk, hcins]
            omega
      · -- the element is rejected
        have hGk : greedy M (l.take (k + 1)) = greedy M (l.take k) := by
          rw [hfold, greedyStep_neg M _ e hacc]
        by_cases heI : e ∈ I
        · -- the competitor takes a rejected element: exchange it for a heavier one
          have hcardk : I.card = (greedy M (l.take k)).card := by rw [hcard, hGk]
          have hI'card : (I.erase e).card + 1 = (greedy M (l.take k)).card := by
            have h1 : (I.erase e).card + 1 = I.card := Finset.card_erase_add_one heI
            omega
          have hI'sub : (↑(I.erase e) : Set α) ⊆ {a | a ∈ l.take k} := by
            intro a ha
            have ha' : a ∈ I := Finset.mem_of_mem_erase (Finset.mem_coe.1 ha)
            have hae : a ≠ e := Finset.ne_of_mem_erase (Finset.mem_coe.1 ha)
            rcases hsub' a ha' with h | h
            · exact h
            · exact absurd h hae
          have hI'indep : (M.restrict {a | a ∈ l.take k}).Indep (↑(I.erase e) : Set α) :=
            Matroid.restrict_indep_iff.2
              ⟨hI.subset (by
                intro a ha
                exact Finset.mem_coe.2 (Finset.mem_of_mem_erase (Finset.mem_coe.1 ha))),
               hI'sub⟩
          have hnotbase : ¬ (M.restrict {a | a ∈ l.take k}).IsBase (↑(I.erase e) : Set α) := by
            intro hb
            have heq : (I.erase e).card = (greedy M (l.take k)).card := by
              have h1 := hb.ncard_eq_ncard_of_isBase (greedy_take_isBase M l k)
              rw [Set.ncard_coe_finset, Set.ncard_coe_finset] at h1
              exact h1
            omega
          obtain ⟨f, hfG, hf_indep⟩ :=
            Matroid.Indep.exists_insert_of_not_isBase hI'indep hnotbase
              (greedy_take_isBase M l k)
          have hfI'c : f ∉ I.erase e := fun h => hfG.2 (Finset.mem_coe.2 h)
          have hfP : f ∈ l.take k :=
            greedy_take_subset M l k (by simpa using hfG.1)
          have hfin : (↑(insert f (I.erase e)) : Set α) ⊆ {a | a ∈ l.take k} := by
            intro a ha
            rcases Finset.mem_insert.1 (Finset.mem_coe.1 ha) with rfl | ha
            · exact hfP
            · exact hI'sub (Finset.mem_coe.2 ha)
          have hcardf : (insert f (I.erase e)).card = (greedy M (l.take k)).card := by
            rw [Finset.card_insert_of_notMem hfI'c]
            exact hI'card
          have hfindep : M.Indep (↑(insert f (I.erase e)) : Set α) := by
            simpa [Finset.coe_insert] using hf_indep.1
          have hIH := ih (insert f (I.erase e)) hfin hfindep hcardf
          have hsumI : ∑ x ∈ I, w x = ∑ x ∈ I.erase e, w x + w e :=
            (Finset.sum_erase_add I w heI).symm
          have hsumf : ∑ x ∈ insert f (I.erase e), w x = ∑ x ∈ I.erase e, w x + w f := by
            rw [Finset.sum_insert hfI'c]; ring
          rw [hGk, hsumI]
          linarith [hIH, hsumf, hw f hfP]
        · -- the competitor avoids it: induct on the smaller prefix
          have hsubk : (↑I : Set α) ⊆ {a | a ∈ l.take k} := by
            intro a ha
            rcases hsub' a (by simpa using ha) with h | h
            · exact h
            · rw [h] at ha
              exact absurd (Finset.mem_coe.1 ha) heI
          rw [hGk]
          exact ih I hsubk hI (by rw [hcard, hGk])
    · -- the list is exhausted; the prefix no longer changes
      have hlen : l.length ≤ k := Nat.le_of_not_lt hk
      have htake : l.take (k + 1) = l.take k := by
        rw [List.take_of_length_le (Nat.le_trans hlen (Nat.le_succ k)),
            List.take_of_length_le hlen]
      rw [htake] at hsub hcard ⊢
      exact ih I hsub hI hcard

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

## Proof

By induction on prefixes, in `greedy_take_optimal`. Write `G k` for `greedy M (l.take k)`;
the invariant is that among all independent `I ⊆ P k` with `I.card = (G k).card`, the greedy
state is heaviest. The case split is on whether `l[k]` is accepted and whether it is already
in `G k`.

* Accepted and new: a competitor either also takes `l[k]` — drop it from both sides and land
  in the induction hypothesis — or it does not, and then it is an independent set of `P k`
  of size `(G k).card + 1`, which `greedy_take_isBase` forbids.
* Rejected: if the competitor avoids `l[k]`, induct; if it takes it, repair by exchange.
  `Indep.exists_insert_of_not_isBase` supplies `f ∈ G k` that replaces it, and
  `w (l[k]) ≤ w f` because `f` occurs earlier in the sorted list. This is the only use of
  `hsorted`, and it is why the hypothesis cannot be dropped.

Two things the proof needed that the statement does not mention: the restriction
`M ↾ P k`, and the fact that all its bases have the same number of elements. The first is
`Minor/Restrict.lean`, the second `IsBase.ncard_eq_ncard_of_isBase`. No rank function is
ever mentioned — the invariant is stated against `(G k).card` rather than `r (P k)`, which
keeps `Rank/` out of the development entirely.

One hypothesis the proof did *not* need: `l.Nodup`. Repeated elements are handled by
`Finset.erase` on the competitor's side and by `w e ≤ w e` on the weight side, so allowing
repetitions costs nothing. -/
theorem greedy_maxWeight (M : Matroid α) [M.Finite] (w : α → ℝ) (l : List α)
    (hcover : ∀ e ∈ M.E, e ∈ l) (hsorted : l.Pairwise (fun a b => w b ≤ w a))
    (hB : M.IsBase (↑(greedy M l) : Set α)) :
    ∀ B' : {B // M.IsBase B}, baseWeight M w B' ≤ baseWeight M w ⟨_, hB⟩ := by
  intro B'
  have hsub : (↑B'.2.finite.toFinset : Set α) ⊆ {a | a ∈ l.take l.length} := by
    rw [List.take_length]
    intro a ha
    rw [Set.Finite.coe_toFinset] at ha
    exact hcover a (B'.2.subset_ground ha)
  have hindep : M.Indep (↑B'.2.finite.toFinset : Set α) := by
    rw [Set.Finite.coe_toFinset]
    exact B'.2.indep
  have hcard : B'.2.finite.toFinset.card = (greedy M (l.take l.length)).card := by
    rw [List.take_length]
    have h1 : (↑B'.2.finite.toFinset : Set α).ncard = (↑(greedy M l) : Set α).ncard := by
      rw [Set.Finite.coe_toFinset]
      exact B'.2.ncard_eq_ncard_of_isBase hB
    rwa [Set.ncard_coe_finset, Set.ncard_coe_finset] at h1
  have hmain := greedy_take_optimal M w l hsorted l.length B'.2.finite.toFinset
    hsub hindep hcard
  rw [List.take_length] at hmain
  have hGeq : hB.finite.toFinset = greedy M l :=
    Finset.coe_inj.1 (Set.Finite.coe_toFinset hB.finite)
  unfold baseWeight weight
  rw [hGeq]
  exact hmain


end StatementGym
