import GreenfieldSmall
import GreenfieldChain

/-- Greenfield and Greenfield, Conjecture 3, with Definitions 2 and 3. -/
def wishpool_target_prop : Prop :=
  ∃ K : ℕ, ∀ k : ℕ, K < k →
    ∃ partition : (Fin k × Fin 3) ≃ Fin (3 * k),
      ∀ group : Fin k,
        Nat.Prime (Finset.univ.sum (fun slot : Fin 3 =>
          2 * (partition (group, slot)).val + 1))

theorem greenfield_of_large (h : OddTail.LargeInterval) : wishpool_target_prop := by
  refine ⟨1, fun k hk => ?_⟩
  obtain ⟨f, hf⟩ := OddTail.fromInterval (OddTail.interval_of_large h) k hk
  refine ⟨f, fun i => ?_⟩
  simpa only [Nat.zero_add] using hf i

#print axioms greenfield_of_large
