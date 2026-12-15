import Mathlib

/-- Greenfield and Greenfield, Conjecture 3, with Definitions 2 and 3. -/
def wishpool_target_prop : Prop :=
  ∃ K : ℕ, ∀ k : ℕ, K < k →
    ∃ partition : (Fin k × Fin 3) ≃ Fin (3 * k),
      ∀ group : Fin k,
        Nat.Prime (Finset.univ.sum (fun slot : Fin 3 =>
          2 * (partition (group, slot)).val + 1))
