import Mathlib.Analysis.Convex.Combination
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

open scoped BigOperators

/-- Full conditional-probability table. Lean settings 0 and 1 correspond to
settings 1 and 2 in the paper. -/
abbrev SymmetricMerminBehaviour (K : ℕ) :=
  (Fin 2 × Fin 2 × Fin 2) × (Fin K × Fin K × Fin K) → ℝ

/-- Each party predetermines an output for each of its two settings. -/
abbrev SymmetricMerminStrategy (K : ℕ) :=
  (Fin 2 → Fin K) × (Fin 2 → Fin K) × (Fin 2 → Fin K)

/-- The full behaviour associated with a deterministic local strategy. -/
def symmetricMerminVertex (K : ℕ) (s : SymmetricMerminStrategy K) :
    SymmetricMerminBehaviour K :=
  fun q =>
    if s.1 q.1.1 = q.2.1 ∧ s.2.1 q.1.2.1 = q.2.2.1 ∧
      s.2.2 q.1.2.2 = q.2.2.2 then 1 else 0

noncomputable def symmetricMerminLocalPolytope (K : ℕ) :
    Set (SymmetricMerminBehaviour K) :=
  convexHull ℝ (Set.range (symmetricMerminVertex K))

/-- Coefficient of the outcome-sum residue in Eq. (18), with all
distinct party permutations included. Here n is the number of settings
labelled 2 in the paper. -/
def symmetricMerminCoefficient (K n t : ℕ) : ℤ :=
  let r : ℤ := (t % K : ℕ)
  let r1 : ℤ := ((t + 1) % K : ℕ)
  if n = 0 then -3 * r - 2 * r1
  else if n = 2 then r
  else r + r1

/-- The LHS of Eq. (18), interpreted on full conditional probabilities. -/
noncomputable def symmetricMerminValue (K : ℕ) (p : SymmetricMerminBehaviour K) : ℝ :=
  ∑ x : Fin 2, ∑ y : Fin 2, ∑ z : Fin 2,
    ∑ a : Fin K, ∑ b : Fin K, ∑ c : Fin K,
      (symmetricMerminCoefficient K (x.val + y.val + z.val)
        (a.val + b.val + c.val) : ℝ) * p ((x, y, z), (a, b, c))

/-- Section IV, Eq. (18), K = 3: validity and a nonempty proper
equality face of affine codimension one in the full local polytope. -/
def wishpool_target_prop : Prop :=
  (∀ p ∈ symmetricMerminLocalPolytope 3, 2 ≤ symmetricMerminValue 3 p) ∧
  (∃ p ∈ symmetricMerminLocalPolytope 3, symmetricMerminValue 3 p = 2) ∧
  (∃ p ∈ symmetricMerminLocalPolytope 3, 2 < symmetricMerminValue 3 p) ∧
  Module.finrank ℝ (vectorSpan ℝ
      {p ∈ symmetricMerminLocalPolytope 3 | symmetricMerminValue 3 p = 2}) + 1 =
    Module.finrank ℝ (vectorSpan ℝ (symmetricMerminLocalPolytope 3))
