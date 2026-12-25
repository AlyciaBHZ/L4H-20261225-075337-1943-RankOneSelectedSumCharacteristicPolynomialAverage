import Mathlib

open scoped BigOperators ComplexOrder

abbrev dfKUMMatrix (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

abbrev dfKUMTuple (k n d : ℕ) := Fin k → Fin n → dfKUMMatrix d

def dfKUMPOVM {k n d : ℕ} (A : dfKUMTuple k n d) : Prop :=
  (∀ x a, (A x a).PosSemidef) ∧
    ∀ x, (∑ a : Fin n, A x a) = 1

def dfKUMPVM {k n d : ℕ} (P : dfKUMTuple k n d) : Prop :=
  dfKUMPOVM P ∧
    (∀ x a, P x a * P x a = P x a) ∧
    (∀ x a b, a ≠ b → P x a * P x b = 0)

noncomputable def dfKUMCycleSum {k n d : ℕ} (A : dfKUMTuple k n d)
    (j : Fin k → Fin n) (x : Fin k) : dfKUMMatrix d := by
  classical
  exact
    ∑ order ∈ (Finset.univ : Finset (Fin (k - 1) ↪ Fin k)).filter
      (fun order => ∀ i, order i ≠ x),
      A x (j x) *
        (List.ofFn (fun i : Fin (k - 1) => A (order i) (j (order i)))).prod *
        A x (j x)

noncomputable def dfKUMAlgebraic {k n d : ℕ} (A : dfKUMTuple k n d) : Prop :=
  dfKUMPOVM A ∧
    ∀ (j : Fin k → Fin n) (x : Fin k),
      dfKUMCycleSum A j x =
        (((k - 1).factorial : ℂ) / (n : ℂ) ^ (k - 1)) • A x (j x)

noncomputable def dfKUMMu (k n : ℕ) : Polynomial ℂ :=
  ∑ i ∈ Finset.range (min k n + 1),
    Polynomial.C
        ((-1 : ℂ) ^ i * (i.factorial : ℂ) * (k.choose i : ℂ) *
          (n.choose i : ℂ) / (n : ℂ) ^ i) *
      Polynomial.X ^ (n - i)

noncomputable def dfKUMSpectral {k n d : ℕ} (r : ℕ)
    (P : dfKUMTuple k n d) : Prop :=
  0 < r ∧ d = n * r ∧ dfKUMPVM P ∧
    (∀ x a, (P x a).rank = r) ∧
    ∀ j : Fin k → Fin n, (∑ x : Fin k, P x (j x)).charpoly = dfKUMMu k n ^ r

noncomputable def dfKUMSelectedSum {k n d : ℕ} (P : dfKUMTuple k n d)
    (j : Fin k → Fin n) : dfKUMMatrix d :=
  ∑ x : Fin k, P x (j x)

/-- The uniform rank-one selected-sum characteristic polynomial identity. -/
def wishpool_target_prop : Prop :=
  ∀ k n : ℕ, 2 ≤ k → 2 ≤ n →
    ∀ P : dfKUMTuple k n n, dfKUMPVM P →
      (∀ x a, (P x a).rank = 1) →
        ((1 : ℂ) / (n : ℂ) ^ k) •
            (∑ j : Fin k → Fin n, (dfKUMSelectedSum P j).charpoly) = dfKUMMu k n
