import PA8B2.Checker
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith

theorem cSeq_pos_step (k M : ℕ) (hk : 1 ≤ k)
    (hprev : ∀ m, M ≤ m → 0 < cSeq k (m + 9))
    (hwin : ∀ m, M ≤ m → m < M + (2 * k + 1) → 0 < cSeq (k + 1) (m + 9)) :
    ∀ m, M ≤ m → 0 < cSeq (k + 1) (m + 9) := by
  intro m hm
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hlt : m < M + (2 * k + 1)
    · exact hwin m hm hlt
    · have hge : 2 * k + 1 ≤ m + 9 := by omega
      rw [cSeq_rec k hk (m + 9) hge]
      have h1 : 0 < cSeq k (m + 9) := hprev m hm
      have hsub : m + 9 - (2 * k + 1) = (m - (2 * k + 1)) + 9 := by omega
      rw [hsub]
      have h2 : 0 < cSeq (k + 1) ((m - (2 * k + 1)) + 9) :=
        ih (m - (2 * k + 1)) (by omega) (by omega)
      linarith

theorem cSeq_pos_range (k1 k2 M : ℕ) (hk1 : 1 ≤ k1) (hle : k1 ≤ k2)
    (hbase : ∀ m, M ≤ m → 0 < cSeq k1 (m + 9))
    (hwin : ∀ j, k1 ≤ j → j < k2 → ∀ m, M ≤ m → m < M + (2 * j + 1) → 0 < cSeq (j + 1) (m + 9)) :
    ∀ k, k1 ≤ k → k ≤ k2 → ∀ m, M ≤ m → 0 < cSeq k (m + 9) := by
  intro k hk_lo hk_hi
  induction k with
  | zero => omega
  | succ j ih =>
    by_cases heq : k1 = j + 1
    · subst heq; exact hbase
    · have hj_lo : k1 ≤ j := by omega
      have hj_hi : j ≤ k2 := by omega
      have hprev := ih hj_lo hj_hi
      exact cSeq_pos_step j M (le_trans hk1 hj_lo) hprev (hwin j hj_lo (by omega))

theorem cSeq_mono_range (k1 k2 M : ℕ) (hk1 : 1 ≤ k1) (hle : k1 ≤ k2)
    (hpos : ∀ j, k1 ≤ j → j < k2 → ∀ m, M ≤ m → 0 < cSeq (j + 1) (m + 9)) :
    ∀ m, M + (2 * k2 - 1) ≤ m → cSeq k1 (m + 9) ≤ cSeq k2 (m + 9) := by
  induction hle with
  | refl => intro m _; exact le_rfl
  | step h ih =>
    rename_i j
    intro m hm
    have hj1 : 1 ≤ j := le_trans hk1 h
    have hge : 2 * j + 1 ≤ m + 9 := by omega
    rw [cSeq_rec j hj1 (m + 9) hge]
    have hsub : m + 9 - (2 * j + 1) = (m - (2 * j + 1)) + 9 := by omega
    rw [hsub]
    have hterm : 0 < cSeq (j + 1) ((m - (2 * j + 1)) + 9) :=
      hpos j h (Nat.lt_succ_self j) (m - (2 * j + 1)) (by omega)
    have hih : cSeq k1 (m + 9) ≤ cSeq j (m + 9) :=
      ih (fun j' h1 h2 => hpos j' h1 (Nat.lt_succ_of_lt h2)) m (by omega)
    linarith

theorem cSeq_telescope (K k n : ℕ) (hK : 1 ≤ K) (hle : K ≤ k) :
    cSeq k n = cSeq K n +
      ∑ j ∈ Finset.Ico K k, if 2 * j + 1 ≤ n then cSeq (j + 1) (n - (2 * j + 1)) else 0 := by
  induction hle with
  | refl => simp
  | step h ih =>
    rename_i j
    have hj1 : 1 ≤ j := le_trans hK h
    rw [Finset.sum_Ico_succ_top h, ← add_assoc, ← ih]
    by_cases hge : 2 * j + 1 ≤ n
    · simp only [hge, ↓reduceIte]
      exact cSeq_rec j hj1 n hge
    · simp only [hge, ↓reduceIte, add_zero]
      exact cSeq_eq_of_lt j hj1 n (by omega)

theorem cSeq_tail_pos_all (B : ℤ)
    (hbeat : ∀ m, 1065 ≤ m → B < cSeq 476 (m + 9))
    (hmid : ∀ k, 476 ≤ k → k ≤ 538 → ∀ m, 942 ≤ m → m < 1065 → 0 < cSeq k (m + 9))
    (hneg0 : ∑ t ∈ (Finset.range 951).filter (fun t => t % 2 = 0), max 0 (-cSeq 476 t) ≤ B)
    (hneg1 : ∑ t ∈ (Finset.range 951).filter (fun t => t % 2 = 1), max 0 (-cSeq 476 t) ≤ B) :
    ∀ m, 942 ≤ m → ∀ k, 476 ≤ k → 0 < cSeq k (m + 9) := by
  intro m hm
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro k hk
    by_cases hlt : m < 1065
    · by_cases hk2 : k ≤ 538
      · exact hmid k hk hk2 m hm hlt
      · have hle : 538 ≤ k := by omega
        have hlt2 : m + 9 < 2 * 538 + 1 := by omega
        rw [cSeq_eq_of_ge 538 k (by omega) hle (m + 9) hlt2]
        exact hmid 538 (by omega) le_rfl m hm hlt
    · have hm_ge : 1065 ≤ m := by omega
      rw [cSeq_telescope 476 k (m + 9) (by omega) hk]
      have hbase : B < cSeq 476 (m + 9) := hbeat m hm_ge
      let S := Finset.Ico 476 k
      let f : ℕ → ℤ := fun j => if 2 * j + 1 ≤ m + 9 then cSeq (j + 1) (m + 9 - (2 * j + 1)) else 0
      let g : ℕ → ℤ := fun j =>
        if 2 * j + 1 ≤ m + 9 ∧ m + 9 - (2 * j + 1) < 951 then
          max 0 (-cSeq 476 (m + 9 - (2 * j + 1)))
        else 0
      have hterm : ∀ j ∈ S, -g j ≤ f j := by
        intro j hj
        have hj_lo : 476 ≤ j := (Finset.mem_Ico.mp hj).1
        dsimp only [f, g]
        by_cases h1 : 2 * j + 1 ≤ m + 9
        · simp only [h1, ↓reduceIte, true_and]
          by_cases h2 : m + 9 - (2 * j + 1) < 951
          · simp only [h2, ↓reduceIte]
            have hlt_j : m + 9 - (2 * j + 1) < 2 * 476 + 1 := by omega
            have heq : cSeq (j + 1) (m + 9 - (2 * j + 1)) = cSeq 476 (m + 9 - (2 * j + 1)) :=
              cSeq_eq_of_ge 476 (j + 1) (by omega) (by omega) (m + 9 - (2 * j + 1)) hlt_j
            rw [heq]
            have := le_max_right (0 : ℤ) (-cSeq 476 (m + 9 - (2 * j + 1)))
            linarith
          · simp only [h2, ↓reduceIte, neg_zero]
            have hm' : 942 ≤ m - (2 * j + 1) := by omega
            have hlt' : m - (2 * j + 1) < m := by omega
            have hsub : m + 9 - (2 * j + 1) = (m - (2 * j + 1)) + 9 := by omega
            rw [hsub]
            exact le_of_lt (ih (m - (2 * j + 1)) hlt' hm' (j + 1) (by omega))
        · simp [h1]
      have hsum_ge : -(∑ j ∈ S, g j) ≤ ∑ j ∈ S, f j := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_le_sum hterm
      let p := (m + 9 - 1) % 2
      let T := (Finset.range 951).filter (fun t => t % 2 = p)
      let S' := S.filter (fun j => 2 * j + 1 ≤ m + 9 ∧ m + 9 - (2 * j + 1) < 951)
      have hsum_g : ∑ j ∈ S, g j = ∑ j ∈ S', max 0 (-cSeq 476 (m + 9 - (2 * j + 1))) := by
        rw [Finset.sum_filter]
      let phi : ℕ → ℕ := fun j => m + 9 - (2 * j + 1)
      have hinj : Set.InjOn phi (S' : Set ℕ) := by
        intro j1 hj1 j2 hj2 heq
        have h1 : 2 * j1 + 1 ≤ m + 9 := (Finset.mem_filter.mp hj1).2.1
        have h2 : 2 * j2 + 1 ≤ m + 9 := (Finset.mem_filter.mp hj2).2.1
        dsimp only [phi] at heq
        omega
      have hsub : S'.image phi ⊆ T := by
        intro t ht
        rcases Finset.mem_image.mp ht with ⟨j, hj, rfl⟩
        have h1 : 2 * j + 1 ≤ m + 9 := (Finset.mem_filter.mp hj).2.1
        have h2 : m + 9 - (2 * j + 1) < 951 := (Finset.mem_filter.mp hj).2.2
        simp only [T, Finset.mem_filter, Finset.mem_range]
        refine ⟨h2, ?_⟩
        dsimp only [phi, p]
        omega
      have hle_T : ∑ j ∈ S', max 0 (-cSeq 476 (phi j)) ≤ ∑ t ∈ T, max 0 (-cSeq 476 t) := by
        have himg : ∑ t ∈ S'.image phi, max 0 (-cSeq 476 t) = ∑ j ∈ S', max 0 (-cSeq 476 (phi j)) :=
          Finset.sum_image (fun a ha b hb h => hinj ha hb h)
        rw [← himg]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun t _ _ => le_max_left 0 _)
      have hT_le_B : ∑ t ∈ T, max 0 (-cSeq 476 t) ≤ B := by
        have hp : p = 0 ∨ p = 1 := by dsimp only [p]; omega
        rcases hp with hp0 | hp1
        · simpa [T, hp0] using hneg0
        · simpa [T, hp1] using hneg1
      linarith
