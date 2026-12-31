import Target
import PA8B2.Checker
import PA8B2.EulerBridge
import PA8B2.LadderBridge
import PA8B2.AssembleC25
import PA8B2.Slices.LadderSlice

theorem strictPartitionDiff_eq_diffPow_qSeq (k : ℕ) :
    ∀ r m, m + r ≤ 2 * k - 1 → strictPartitionDiff r m = diffPow r (qSeq k) (m + r) := by
  intro r
  induction r with
  | zero =>
    intro m hm
    simp only [strictPartitionDiff, diffPow, Nat.add_zero]
    exact card_distincts_eq_qSeq k m hm
  | succ r ih =>
    intro m hm
    have h1 := ih (m + 1) (by omega)
    have h2 := ih m (by omega)
    simp only [strictPartitionDiff, diffPow, diff1]
    have hne : m + (r + 1) ≠ 0 := by omega
    simp only [hne, ↓reduceIte]
    have hsub : m + (r + 1) - 1 = m + r := by omega
    have hadd : m + 1 + r = m + (r + 1) := by omega
    rw [hsub, ← hadd, h1, h2]

theorem wishpool_solution : wishpool_target_prop := by
  have hc25 := c25_bounds
  have hall := ladCheckAll_sound hc25.1 hc25.2 slice_ladder_all
  intro m
  let k := max 476 (m + 5)
  have hk1 : 1 ≤ k := by omega
  have hk476 : 476 ≤ k := le_max_left _ _
  have hm_le : m + 9 ≤ 2 * k - 1 := by omega
  rw [strictPartitionDiff_eq_diffPow_qSeq k 9 m hm_le]
  rw [diffPow9_qSeq_eq_cSeq k hk1 (m + 9)]
  exact hall m k hk476
