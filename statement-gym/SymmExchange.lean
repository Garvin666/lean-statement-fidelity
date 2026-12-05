/-
statement-gym · rep 10 — Brualdi's symmetric exchange theorem

For bases `A, C` and `a ∈ A \ C` there is `b ∈ C \ A` such that **both** `A - a + b` and
`C - b + a` are bases. `IsBase.exchange` gives only the first half, with `b` chosen
existentially, and `grep -rn "Brualdi\|symmetric exchange" Mathlib/` is empty. Rep 9 measured
this as the single theorem standing between `isMaxWeight_of_exchange` and a proof; this file
supplies it, so `MatroidWeightFinite.lean` can now discharge its last `sorry`.

The proof is the classical one, and that it fits in this space is the finding: Mathlib's
`fundCircuit` already carries existence, uniqueness, and the closure property, so what is left
is one hyperplane argument.

  * Let `F = M.fundCircuit a C`, the unique circuit inside `insert a C`. Then `a ∈ F` and
    `F \ {a} ⊆ C`.
  * `a ∉ M.closure (A \ {a})`: otherwise `insert a (A \ {a}) = A` would be dependent.
  * If `F \ {a}` were contained in `M.closure (A \ {a})`, so would `M.closure (F \ {a})`, and
    `a ∈ M.closure (F \ {a})` because `F` is a circuit. Contradiction.
  * So some `b ∈ F \ {a}` lies outside the flat `M.closure (A \ {a})`. Then
    `insert b (A \ {a})` is a base by `IsBase.exchange_base_of_notMem_closure`, and
    `insert a (C \ {b})` is a base because `Indep.mem_fundCircuit_iff` says exactly that
    `insert a C \ {b}` is independent, while its closure is everything: `C` spans, and
    `b ∈ M.closure (C \ {b})` because `b` lies on the circuit `F`.

What is *not* used is worth stating: no finiteness, no rank, no augmentation, no induction.
The theorem holds in every matroid. So the `[M.Finite]` in `isMaxWeight_of_exchange` is a
hypothesis of `weight` (a sum over a `Finset`), not of the combinatorics — the weighted
The weighted theorem inherits it from the definition of its own objective function.

Measured on mathlib @ d13f23b7, Lean v4.34.1.
-/
import Mathlib.Combinatorics.Matroid.Circuit
import Mathlib.Combinatorics.Matroid.Closure

namespace StatementGym

variable {α : Type*}

/-- **Brualdi's symmetric exchange theorem.**

For bases `A`, `C` and `a ∈ A \ C` there is `b ∈ C \ A` for which both one-element exchanges
are bases. The two halves are *different* bases, and that is the whole content: Mathlib's
`IsBase.exchange` produces `b` such that `A - a + b` is a base, but the `b` it returns need
not make `C - b + a` a base, and vice versa. `isMaxWeight_of_exchange` needs the same `b` on
both sides, one as the improving exchange and the other as the base that stays optimal.

The `b` found here is any element of the fundamental circuit `M.fundCircuit a C` that lies
outside the flat `M.closure (A \ {a})`; such an element exists because `a` itself is in the
closure of the rest of that circuit but not in `M.closure (A \ {a})`. -/
theorem exists_symmExchange {M : Matroid α} {A C : Set α} (hA : M.IsBase A) (hC : M.IsBase C)
    {a : α} (ha : a ∈ A \ C) :
    ∃ b ∈ C \ A, M.IsBase (insert a (C \ {b})) ∧ M.IsBase (insert b (A \ {a})) := by
  classical
  obtain ⟨haA, haC⟩ := ha
  -- The fundamental circuit of `a` in `C + a`; `a ∉ C` makes it a genuine circuit.
  have hcir : M.IsCircuit (M.fundCircuit a C) :=
    hC.fundCircuit_isCircuit (hA.subset_ground haA) haC
  have hmem : a ∈ M.fundCircuit a C := M.mem_fundCircuit a C
  have hsub : M.fundCircuit a C ⊆ insert a C := M.fundCircuit_subset_insert a C
  -- `a` is outside the flat spanned by `A - a`, or `A` would be dependent
  have hanot : a ∉ M.closure (A \ {a}) := by
    have hins : insert a (A \ {a}) = A := by
      rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem haA]
    have hI : M.Indep (A \ {a}) := hA.indep.sdiff {a}
    rw [hI.notMem_closure_iff (hA.subset_ground haA), hins]
    exact ⟨hA.indep, by simp⟩
  -- hence the rest of the circuit is not contained in that flat either
  have hout : ∃ b, b ∈ M.fundCircuit a C \ {a} ∧ b ∉ M.closure (A \ {a}) := by
    by_contra hcon
    have hcon' : M.fundCircuit a C \ {a} ⊆ M.closure (A \ {a}) := by
      intro b hb
      by_contra hb'
      exact hcon ⟨b, hb, hb'⟩
    have hcl : M.closure (M.fundCircuit a C \ {a}) ⊆ M.closure (A \ {a}) := by
      calc M.closure (M.fundCircuit a C \ {a})
          ⊆ M.closure (M.closure (A \ {a})) := M.closure_subset_closure hcon'
        _ = M.closure (A \ {a}) := (M.isFlat_closure (X := A \ {a})).closure
    exact hanot (hcl (hcir.mem_closure_sdiff_singleton_of_mem hmem))
  obtain ⟨b, ⟨hbF, hbne⟩, hbcl⟩ := hout
  -- `b` sits on the circuit, so it is in `C` but not in `A`
  have hbC : b ∈ C := by
    rcases hsub hbF with h | h
    · exact absurd h hbne
    · exact h
  have hbA : b ∉ A := fun hbA' =>
    hbcl (M.subset_closure (A \ {a}) (Set.sdiff_subset.trans hA.subset_ground) ⟨hbA', hbne⟩)
  have hbE : b ∈ M.E := hC.subset_ground hbC
  refine ⟨b, ⟨hbC, hbA⟩, ?_, hA.exchange_base_of_notMem_closure haA hbcl hbE⟩
  -- `insert a (C \ {b})` is a base: independent by the fundamental-circuit criterion, and
  -- spanning because `C` spans and `b` lies in the closure of `C - b`
  have hind : M.Indep (insert a C \ {b}) :=
    (hC.indep.mem_fundCircuit_iff (by rw [hC.closure_eq]; exact hA.subset_ground haA) haC).1 hbF
  have hab : a ≠ b := fun h => haC (h.symm ▸ hbC)
  have hEq : insert a C \ {b} = insert a (C \ {b}) :=
    (Set.insert_sdiff_singleton_comm hab C).symm
  have hspan : M.E ⊆ M.closure (insert a (C \ {b})) := by
    rw [← hC.closure_eq]
    refine M.closure_subset_closure_of_subset_closure ?_
    have hXE : insert a (C \ {b}) ⊆ M.E := by
      rintro x (h | ⟨h, _⟩)
      · exact h.symm ▸ hA.subset_ground haA
      · exact hC.subset_ground h
    have hbcl' : b ∈ M.closure (insert a (C \ {b})) := by
      refine M.closure_subset_closure ?_ (hcir.mem_closure_sdiff_singleton_of_mem hbF)
      rintro x ⟨hxF, hxb⟩
      rcases hsub hxF with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h, hxb⟩
    intro x hx
    rcases eq_or_ne x b with h | hne
    · rwa [h]
    · exact M.subset_closure _ hXE (Or.inr ⟨hx, hne⟩)
  exact (hEq ▸ hind).isBase_of_ground_subset_closure hspan

end StatementGym
