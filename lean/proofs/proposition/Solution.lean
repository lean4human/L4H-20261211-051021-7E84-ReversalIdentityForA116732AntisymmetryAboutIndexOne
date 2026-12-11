import Target

/-!
A116732 extended to all integers: existence, uniqueness and the reversal
identity `u n = - u (2 - n)`.

* Existence: run the recurrence forward from `u 0, …, u 3` (`a116732_fwd`) and backward
  from `u 3, u 2, u 1, u 0` (`a116732_bwd k = u (3 - k)`). The characteristic polynomial
  `x^4 - x^3 - x^2 - x + 1` is palindromic, so the backward sequence obeys the
  same recurrence.
* Uniqueness: two solutions agree on `0, 1, 2, 3`, hence on every index by
  strong induction upward and downward.
* Reversal: `n ↦ - u (2 - n)` is again a solution (the recurrence at `6 - n`),
  with the same initial values because `u (-1) = -1`; uniqueness finishes.
-/

/-- The recurrence run forward on `ℕ`. -/
def a116732_fwd : ℕ → ℤ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 1
  | n + 4 => a116732_fwd (n + 3) + a116732_fwd (n + 2) + a116732_fwd (n + 1) - a116732_fwd n

/-- The recurrence run backward: `a116732_bwd k` is the value at index `3 - k`. -/
def a116732_bwd : ℕ → ℤ
  | 0 => 1
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | n + 4 => a116732_bwd (n + 3) + a116732_bwd (n + 2) + a116732_bwd (n + 1) - a116732_bwd n

/-- The two-sided sequence. -/
def a116732_U (n : ℤ) : ℤ := if 0 ≤ n then a116732_fwd n.toNat else a116732_bwd (3 - n).toNat

lemma a116732_U_nat (k : ℕ) : a116732_U k = a116732_fwd k := by
  simp [a116732_U]

lemma a116732_U_three_sub (k : ℕ) : a116732_U (3 - k) = a116732_bwd k := by
  unfold a116732_U
  split_ifs with hk
  · have hk' : k ≤ 3 := by omega
    interval_cases k <;> rfl
  · rw [show (3 : ℤ) - (3 - (k : ℤ)) = (k : ℤ) by ring]
    simp

lemma a116732_U_rec (n : ℤ) : a116732_U n = a116732_U (n - 1) + a116732_U (n - 2) + a116732_U (n - 3) - a116732_U (n - 4) := by
  by_cases hn : 4 ≤ n
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = (m : ℤ) + 4 :=
      ⟨(n - 4).toNat, by rw [Int.toNat_of_nonneg (by omega)]; ring⟩
    rw [show (m : ℤ) + 4 - 1 = ((m + 3 : ℕ) : ℤ) by push_cast; ring,
      show (m : ℤ) + 4 - 2 = ((m + 2 : ℕ) : ℤ) by push_cast; ring,
      show (m : ℤ) + 4 - 3 = ((m + 1 : ℕ) : ℤ) by push_cast; ring,
      show (m : ℤ) + 4 - 4 = ((m : ℕ) : ℤ) by ring,
      show (m : ℤ) + 4 = ((m + 4 : ℕ) : ℤ) by push_cast; ring]
    simp only [a116732_U_nat]
    rfl
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = 3 - (k : ℤ) :=
      ⟨(3 - n).toNat, by rw [Int.toNat_of_nonneg (by omega)]; ring⟩
    rw [show (3 : ℤ) - k - 1 = 3 - ((k + 1 : ℕ) : ℤ) by push_cast; ring,
      show (3 : ℤ) - k - 2 = 3 - ((k + 2 : ℕ) : ℤ) by push_cast; ring,
      show (3 : ℤ) - k - 3 = 3 - ((k + 3 : ℕ) : ℤ) by push_cast; ring,
      show (3 : ℤ) - k - 4 = 3 - ((k + 4 : ℕ) : ℤ) by push_cast; ring]
    simp only [a116732_U_three_sub]
    have h4 : a116732_bwd (k + 4) = a116732_bwd (k + 3) + a116732_bwd (k + 2) + a116732_bwd (k + 1) - a116732_bwd k := rfl
    linarith

lemma a116732_U_isExt : IsExtU a116732_U :=
  ⟨by decide, by decide, by decide, by decide, a116732_U_rec⟩

/-- Two solutions of the recurrence with the same four initial values coincide. -/
lemma a116732_uniq {u v : ℤ → ℤ} (hu : IsExtU u) (hv : IsExtU v) : u = v := by
  obtain ⟨hu0, hu1, hu2, hu3, hur⟩ := hu
  obtain ⟨hv0, hv1, hv2, hv3, hvr⟩ := hv
  have hnat : ∀ k : ℕ, u k = v k := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      rcases k with _ | _ | _ | _ | j
      · simp [hu0, hv0]
      · simp [hu1, hv1]
      · norm_num [hu2, hv2]
      · norm_num [hu3, hv3]
      · show u ((j + 4 : ℕ) : ℤ) = v ((j + 4 : ℕ) : ℤ)
        have e := hur ((j + 4 : ℕ) : ℤ)
        have e' := hvr ((j + 4 : ℕ) : ℤ)
        rw [show ((j + 4 : ℕ) : ℤ) - 1 = ((j + 3 : ℕ) : ℤ) by push_cast; ring,
          show ((j + 4 : ℕ) : ℤ) - 2 = ((j + 2 : ℕ) : ℤ) by push_cast; ring,
          show ((j + 4 : ℕ) : ℤ) - 3 = ((j + 1 : ℕ) : ℤ) by push_cast; ring,
          show ((j + 4 : ℕ) : ℤ) - 4 = ((j : ℕ) : ℤ) by push_cast; ring] at e e'
        have i0 := ih j (by omega)
        have i1 := ih (j + 1) (by omega)
        have i2 := ih (j + 2) (by omega)
        have i3 := ih (j + 3) (by omega)
        linarith
  have hneg : ∀ k : ℕ, u (3 - k) = v (3 - k) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      rcases k with _ | _ | _ | _ | j
      · simp [hu3, hv3]
      · norm_num [hu2, hv2]
      · norm_num [hu1, hv1]
      · norm_num [hu0, hv0]
      · show u (3 - ((j + 4 : ℕ) : ℤ)) = v (3 - ((j + 4 : ℕ) : ℤ))
        have e := hur (3 - (j : ℤ))
        have e' := hvr (3 - (j : ℤ))
        rw [show (3 : ℤ) - j - 1 = 3 - ((j + 1 : ℕ) : ℤ) by push_cast; ring,
          show (3 : ℤ) - j - 2 = 3 - ((j + 2 : ℕ) : ℤ) by push_cast; ring,
          show (3 : ℤ) - j - 3 = 3 - ((j + 3 : ℕ) : ℤ) by push_cast; ring,
          show (3 : ℤ) - j - 4 = 3 - ((j + 4 : ℕ) : ℤ) by push_cast; ring] at e e'
        have i0 := ih j (by omega)
        have i1 := ih (j + 1) (by omega)
        have i2 := ih (j + 2) (by omega)
        have i3 := ih (j + 3) (by omega)
        linarith
  funext n
  by_cases hn : 0 ≤ n
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k := ⟨n.toNat, (Int.toNat_of_nonneg hn).symm⟩
    exact hnat k
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = 3 - (k : ℤ) :=
      ⟨(3 - n).toNat, by rw [Int.toNat_of_nonneg (by omega)]; ring⟩
    exact hneg k

/-- The reflected sequence `n ↦ - u (2 - n)` is again an extended A116732. -/
lemma a116732_reflect_isExt {u : ℤ → ℤ} (hu : IsExtU u) : IsExtU (fun n => - u (2 - n)) := by
  obtain ⟨h0, h1, h2, h3, hr⟩ := hu
  have hm1 : u (-1) = -1 := by
    have e := hr 3
    norm_num [h0, h1, h2, h3] at e
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [h2]
  · norm_num [h1]
  · norm_num [h0]
  · norm_num [hm1]
  · intro n
    show -u (2 - n) = -u (2 - (n - 1)) + -u (2 - (n - 2)) + -u (2 - (n - 3)) - -u (2 - (n - 4))
    have e := hr (2 - (n - 4))
    rw [show (2 : ℤ) - (n - 4) - 1 = 2 - (n - 3) by ring,
      show (2 : ℤ) - (n - 4) - 2 = 2 - (n - 2) by ring,
      show (2 : ℤ) - (n - 4) - 3 = 2 - (n - 1) by ring,
      show (2 : ℤ) - (n - 4) - 4 = 2 - n by ring] at e
    linarith


theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨⟨a116732_U, a116732_U_isExt, fun v hv => a116732_uniq hv a116732_U_isExt⟩, ?_⟩
  intro u hu n
  exact congrFun (a116732_uniq hu (a116732_reflect_isExt hu)) n
