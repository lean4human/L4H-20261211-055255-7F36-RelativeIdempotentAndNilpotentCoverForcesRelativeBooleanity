import Target

/-!
Counterexample. Take `R = ℤ/4ℤ` (lifted to the required universe) and `S = {1, 3}`,
the powers of `3`. The elements `0, 1, 3` are `S`-idempotent (`3 * 3 = 1 = 3 ^ 2`), and
`2` is `S`-nilpotent (`1 * 2 ^ 2 = 0`), so `R` is covered. But `2` is not `S`-idempotent:
`s * 2 = 2` for every power `s` of `3`, while `2 ^ 2 = 0`.
-/

theorem rb_pow_three_mul_two (n : ℕ) : (3 : ZMod 4) ^ n * 2 = 2 := by
  induction n with
  | zero => decide
  | succ k ih =>
    rw [pow_succ, mul_assoc, show (3 : ZMod 4) * 2 = 2 * 3 from by decide, ← mul_assoc, ih]
    decide

theorem rb_cases (x : ZMod 4) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
  revert x
  decide

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  let S : Submonoid (ULift (ZMod 4)) := Submonoid.powers (ULift.up 3)
  have cover : ∀ a : ULift (ZMod 4),
      (∃ s : ULift (ZMod 4), s ∈ S ∧ s * a = a ^ 2) ∨
      (∃ s : ULift (ZMod 4), s ∈ S ∧ ∃ n : ℕ, 0 < n ∧ s * a ^ n = 0) := by
    intro a
    rcases rb_cases a.down with ha | ha | ha | ha
    · refine Or.inl ⟨1, S.one_mem, ?_⟩
      apply ULift.ext
      simp only [ULift.mul_down, ULift.pow_down, ULift.one_down, ha]
      decide
    · refine Or.inl ⟨1, S.one_mem, ?_⟩
      apply ULift.ext
      simp only [ULift.mul_down, ULift.pow_down, ULift.one_down, ha]
      decide
    · refine Or.inr ⟨1, S.one_mem, 2, by norm_num, ?_⟩
      apply ULift.ext
      simp only [ULift.mul_down, ULift.pow_down, ULift.one_down, ULift.zero_down, ha]
      decide
    · refine Or.inl ⟨ULift.up 3, Submonoid.mem_powers _, ?_⟩
      apply ULift.ext
      simp only [ULift.mul_down, ULift.pow_down, ha]
      decide
  obtain ⟨s, hs, hsa⟩ := h (ULift (ZMod 4)) S cover (ULift.up 2)
  obtain ⟨n, rfl⟩ := hs
  have hd := congrArg ULift.down hsa
  simp only [ULift.mul_down, ULift.pow_down] at hd
  rw [rb_pow_three_mul_two n] at hd
  exact absurd hd (by decide)
