import Mathlib

universe u

def wishpool_target_prop : Prop :=
  ∀ (R : Type u) [CommRing R] (S : Submonoid R),
    (∀ a : R,
      (∃ s : R, s ∈ S ∧ s * a = a ^ 2) ∨
      (∃ s : R, s ∈ S ∧ ∃ n : ℕ, 0 < n ∧ s * a ^ n = 0)) →
    ∀ a : R, ∃ s : R, s ∈ S ∧ s * a = a ^ 2
