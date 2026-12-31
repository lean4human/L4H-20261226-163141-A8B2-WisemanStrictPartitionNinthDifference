import PA8B2.Checker
import PA8B2.TripleConv
import PA8B2.BlockCheck
import PA8B2.BlockBridge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import PA8B2.Slices.TripleT0
import PA8B2.Slices.TripleT1
import PA8B2.Slices.TripleT2
import PA8B2.Slices.TripleT3
import PA8B2.Slices.TripleT4
import PA8B2.Slices.TripleT5
import PA8B2.Slices.TripleT6
import PA8B2.Slices.TripleT7

theorem triple_T0_bounds :
    let f := divStep 37 (divStep 31 (divStep 3 (diffPow 1 delta0)))
    (∀ n, 11030 < n → 0 ≤ f n) ∧
    (∑ k ∈ Finset.range (11030 + 1), max 0 (-f k) ≤ (1995 : ℤ)) ∧
    (∀ n, ((n / 3441 : ℕ) : ℤ) - (4 : ℤ) ≤ f n) ∧
    (∀ n, f n ≤ ((n / 3441 : ℕ) : ℤ) + (5 : ℤ)) := by
  have hr := ladRunTriple_ok [3, 31, 37] 3441 11030 4 5 4096 16 4 1995
    (by omega) (by omega) (by omega) (by norm_num) (by norm_num)
    (by intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl | rfl <;> omega)
    slice_triple_T0
  have heq : divSteps [3, 31, 37] (diffPow 1 delta0) = divStep 37 (divStep 31 (divStep 3 (diffPow 1 delta0))) := rfl
  rw [heq] at hr
  have hS : ∑ k ∈ Finset.range (11030 + 1), max 0 (-divStep 37 (divStep 31 (divStep 3 (diffPow 1 delta0))) k) ≤ (1995 : ℤ) := by
    have hsub : ∑ k ∈ Finset.range (11030 + 1), max 0 (-divStep 37 (divStep 31 (divStep 3 (diffPow 1 delta0))) k) =
        ∑ k ∈ Finset.range (4 * 4096), (if k ≤ 11030 then max 0 (-divStep 37 (divStep 31 (divStep 3 (diffPow 1 delta0))) k) else 0) := by
      rw [← Finset.sum_filter]
      have hf : (Finset.range (4 * 4096)).filter (fun k => k ≤ 11030) = Finset.range (11030 + 1) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hf]
    have h1 := hr.1; norm_num at h1; rw [hsub, ← h1]
  have hcomm : ∀ n, divStep 37 (divStep 31 (divStep 3 (diffPow 1 delta0))) n =
      diff1 (divStep 37 (divStep 31 (divStep 3 delta0))) n := by
    intro n; exact (diffPow_divSteps 1 [3, 31, 37] delta0 n).symm
  have hper : ∀ n, divStep 37 (divStep 31 (divStep 3 (diffPow 1 delta0))) (n + 3441) =
      divStep 37 (divStep 31 (divStep 3 (diffPow 1 delta0))) n + 1 := by
    intro n
    rw [hcomm, hcomm]
    exact triple_period 3 31 37 (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) n
  have htb := triple_bounds_of_period 3441 11030 (4 : ℤ) (5 : ℤ) (by omega)
    (divStep 37 (divStep 31 (divStep 3 (diffPow 1 delta0)))) hper
    (fun r hrlt => by have := hr.2.1 r (by omega); rw [Nat.div_eq_of_lt hrlt] at this; norm_num at this; exact this)
    (fun r hrlt => by have := hr.2.2.1 r (by omega); rw [Nat.div_eq_of_lt hrlt] at this; norm_num at this; exact this)
    (fun n hn1 hn2 => hr.2.2.2 n (by omega) hn1)
  exact ⟨htb.1, hS, htb.2.1, htb.2.2⟩

theorem triple_T1_bounds :
    let f := divStep 47 (divStep 21 (divStep 17 (diffPow 1 delta0)))
    (∀ n, 44116 < n → 0 ≤ f n) ∧
    (∑ k ∈ Finset.range (44116 + 1), max 0 (-f k) ≤ (5200 : ℤ)) ∧
    (∀ n, ((n / 16779 : ℕ) : ℤ) - (3 : ℤ) ≤ f n) ∧
    (∀ n, f n ≤ ((n / 16779 : ℕ) : ℤ) + (4 : ℤ)) := by
  have hr := ladRunTriple_ok [17, 21, 47] 16779 44116 3 4 4096 16 15 5200
    (by omega) (by omega) (by omega) (by norm_num) (by norm_num)
    (by intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl | rfl <;> omega)
    slice_triple_T1
  have heq : divSteps [17, 21, 47] (diffPow 1 delta0) = divStep 47 (divStep 21 (divStep 17 (diffPow 1 delta0))) := rfl
  rw [heq] at hr
  have hS : ∑ k ∈ Finset.range (44116 + 1), max 0 (-divStep 47 (divStep 21 (divStep 17 (diffPow 1 delta0))) k) ≤ (5200 : ℤ) := by
    have hsub : ∑ k ∈ Finset.range (44116 + 1), max 0 (-divStep 47 (divStep 21 (divStep 17 (diffPow 1 delta0))) k) =
        ∑ k ∈ Finset.range (15 * 4096), (if k ≤ 44116 then max 0 (-divStep 47 (divStep 21 (divStep 17 (diffPow 1 delta0))) k) else 0) := by
      rw [← Finset.sum_filter]
      have hf : (Finset.range (15 * 4096)).filter (fun k => k ≤ 44116) = Finset.range (44116 + 1) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hf]
    have h1 := hr.1; norm_num at h1; rw [hsub, ← h1]
  have hcomm : ∀ n, divStep 47 (divStep 21 (divStep 17 (diffPow 1 delta0))) n =
      diff1 (divStep 47 (divStep 21 (divStep 17 delta0))) n := by
    intro n; exact (diffPow_divSteps 1 [17, 21, 47] delta0 n).symm
  have hper : ∀ n, divStep 47 (divStep 21 (divStep 17 (diffPow 1 delta0))) (n + 16779) =
      divStep 47 (divStep 21 (divStep 17 (diffPow 1 delta0))) n + 1 := by
    intro n
    rw [hcomm, hcomm]
    exact triple_period 17 21 47 (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) n
  have htb := triple_bounds_of_period 16779 44116 (3 : ℤ) (4 : ℤ) (by omega)
    (divStep 47 (divStep 21 (divStep 17 (diffPow 1 delta0)))) hper
    (fun r hrlt => by have := hr.2.1 r (by omega); rw [Nat.div_eq_of_lt hrlt] at this; norm_num at this; exact this)
    (fun r hrlt => by have := hr.2.2.1 r (by omega); rw [Nat.div_eq_of_lt hrlt] at this; norm_num at this; exact this)
    (fun n hn1 hn2 => hr.2.2.2 n (by omega) hn1)
  exact ⟨htb.1, hS, htb.2.1, htb.2.2⟩

theorem triple_T2_bounds :
    let f := divStep 39 (divStep 29 (divStep 5 (diffPow 1 delta0)))
    (∀ n, 12871 < n → 0 ≤ f n) ∧
    (∑ k ∈ Finset.range (12871 + 1), max 0 (-f k) ≤ (1820 : ℤ)) ∧
    (∀ n, ((n / 5655 : ℕ) : ℤ) - (3 : ℤ) ≤ f n) ∧
    (∀ n, f n ≤ ((n / 5655 : ℕ) : ℤ) + (4 : ℤ)) := by
  have hr := ladRunTriple_ok [5, 29, 39] 5655 12871 3 4 4096 16 5 1820
    (by omega) (by omega) (by omega) (by norm_num) (by norm_num)
    (by intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl | rfl <;> omega)
    slice_triple_T2
  have heq : divSteps [5, 29, 39] (diffPow 1 delta0) = divStep 39 (divStep 29 (divStep 5 (diffPow 1 delta0))) := rfl
  rw [heq] at hr
  have hS : ∑ k ∈ Finset.range (12871 + 1), max 0 (-divStep 39 (divStep 29 (divStep 5 (diffPow 1 delta0))) k) ≤ (1820 : ℤ) := by
    have hsub : ∑ k ∈ Finset.range (12871 + 1), max 0 (-divStep 39 (divStep 29 (divStep 5 (diffPow 1 delta0))) k) =
        ∑ k ∈ Finset.range (5 * 4096), (if k ≤ 12871 then max 0 (-divStep 39 (divStep 29 (divStep 5 (diffPow 1 delta0))) k) else 0) := by
      rw [← Finset.sum_filter]
      have hf : (Finset.range (5 * 4096)).filter (fun k => k ≤ 12871) = Finset.range (12871 + 1) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hf]
    have h1 := hr.1; norm_num at h1; rw [hsub, ← h1]
  have hcomm : ∀ n, divStep 39 (divStep 29 (divStep 5 (diffPow 1 delta0))) n =
      diff1 (divStep 39 (divStep 29 (divStep 5 delta0))) n := by
    intro n; exact (diffPow_divSteps 1 [5, 29, 39] delta0 n).symm
  have hper : ∀ n, divStep 39 (divStep 29 (divStep 5 (diffPow 1 delta0))) (n + 5655) =
      divStep 39 (divStep 29 (divStep 5 (diffPow 1 delta0))) n + 1 := by
    intro n
    rw [hcomm, hcomm]
    exact triple_period 5 29 39 (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) n
  have htb := triple_bounds_of_period 5655 12871 (3 : ℤ) (4 : ℤ) (by omega)
    (divStep 39 (divStep 29 (divStep 5 (diffPow 1 delta0)))) hper
    (fun r hrlt => by have := hr.2.1 r (by omega); rw [Nat.div_eq_of_lt hrlt] at this; norm_num at this; exact this)
    (fun r hrlt => by have := hr.2.2.1 r (by omega); rw [Nat.div_eq_of_lt hrlt] at this; norm_num at this; exact this)
    (fun n hn1 hn2 => hr.2.2.2 n (by omega) hn1)
  exact ⟨htb.1, hS, htb.2.1, htb.2.2⟩

theorem triple_T3_bounds :
    let f := divStep 49 (divStep 19 (divStep 15 (diffPow 1 delta0)))
    (∀ n, 57821 < n → 0 ≤ f n) ∧
    (∑ k ∈ Finset.range (57821 + 1), max 0 (-f k) ≤ (10120 : ℤ)) ∧
    (∀ n, ((n / 13965 : ℕ) : ℤ) - (5 : ℤ) ≤ f n) ∧
    (∀ n, f n ≤ ((n / 13965 : ℕ) : ℤ) + (6 : ℤ)) := by
  have hr := ladRunTriple_ok [15, 19, 49] 13965 57821 5 6 4096 16 18 10120
    (by omega) (by omega) (by omega) (by norm_num) (by norm_num)
    (by intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl | rfl <;> omega)
    slice_triple_T3
  have heq : divSteps [15, 19, 49] (diffPow 1 delta0) = divStep 49 (divStep 19 (divStep 15 (diffPow 1 delta0))) := rfl
  rw [heq] at hr
  have hS : ∑ k ∈ Finset.range (57821 + 1), max 0 (-divStep 49 (divStep 19 (divStep 15 (diffPow 1 delta0))) k) ≤ (10120 : ℤ) := by
    have hsub : ∑ k ∈ Finset.range (57821 + 1), max 0 (-divStep 49 (divStep 19 (divStep 15 (diffPow 1 delta0))) k) =
        ∑ k ∈ Finset.range (18 * 4096), (if k ≤ 57821 then max 0 (-divStep 49 (divStep 19 (divStep 15 (diffPow 1 delta0))) k) else 0) := by
      rw [← Finset.sum_filter]
      have hf : (Finset.range (18 * 4096)).filter (fun k => k ≤ 57821) = Finset.range (57821 + 1) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hf]
    have h1 := hr.1; norm_num at h1; rw [hsub, ← h1]
  have hcomm : ∀ n, divStep 49 (divStep 19 (divStep 15 (diffPow 1 delta0))) n =
      diff1 (divStep 49 (divStep 19 (divStep 15 delta0))) n := by
    intro n; exact (diffPow_divSteps 1 [15, 19, 49] delta0 n).symm
  have hper : ∀ n, divStep 49 (divStep 19 (divStep 15 (diffPow 1 delta0))) (n + 13965) =
      divStep 49 (divStep 19 (divStep 15 (diffPow 1 delta0))) n + 1 := by
    intro n
    rw [hcomm, hcomm]
    exact triple_period 15 19 49 (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) n
  have htb := triple_bounds_of_period 13965 57821 (5 : ℤ) (6 : ℤ) (by omega)
    (divStep 49 (divStep 19 (divStep 15 (diffPow 1 delta0)))) hper
    (fun r hrlt => by have := hr.2.1 r (by omega); rw [Nat.div_eq_of_lt hrlt] at this; norm_num at this; exact this)
    (fun r hrlt => by have := hr.2.2.1 r (by omega); rw [Nat.div_eq_of_lt hrlt] at this; norm_num at this; exact this)
    (fun n hn1 hn2 => hr.2.2.2 n (by omega) hn1)
  exact ⟨htb.1, hS, htb.2.1, htb.2.2⟩

theorem triple_T4_bounds :
    let f := divStep 41 (divStep 27 (divStep 7 (diffPow 1 delta0)))
    (∀ n, 12629 < n → 0 ≤ f n) ∧
    (∑ k ∈ Finset.range (12629 + 1), max 0 (-f k) ≤ (1449 : ℤ)) ∧
    (∀ n, ((n / 7749 : ℕ) : ℤ) - (2 : ℤ) ≤ f n) ∧
    (∀ n, f n ≤ ((n / 7749 : ℕ) : ℤ) + (3 : ℤ)) := by
  have hr := ladRunTriple_ok [7, 27, 41] 7749 12629 2 3 4096 16 5 1449
    (by omega) (by omega) (by omega) (by norm_num) (by norm_num)
    (by intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl | rfl <;> omega)
    slice_triple_T4
  have heq : divSteps [7, 27, 41] (diffPow 1 delta0) = divStep 41 (divStep 27 (divStep 7 (diffPow 1 delta0))) := rfl
  rw [heq] at hr
  have hS : ∑ k ∈ Finset.range (12629 + 1), max 0 (-divStep 41 (divStep 27 (divStep 7 (diffPow 1 delta0))) k) ≤ (1449 : ℤ) := by
    have hsub : ∑ k ∈ Finset.range (12629 + 1), max 0 (-divStep 41 (divStep 27 (divStep 7 (diffPow 1 delta0))) k) =
        ∑ k ∈ Finset.range (5 * 4096), (if k ≤ 12629 then max 0 (-divStep 41 (divStep 27 (divStep 7 (diffPow 1 delta0))) k) else 0) := by
      rw [← Finset.sum_filter]
      have hf : (Finset.range (5 * 4096)).filter (fun k => k ≤ 12629) = Finset.range (12629 + 1) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hf]
    have h1 := hr.1; norm_num at h1; rw [hsub, ← h1]
  have hcomm : ∀ n, divStep 41 (divStep 27 (divStep 7 (diffPow 1 delta0))) n =
      diff1 (divStep 41 (divStep 27 (divStep 7 delta0))) n := by
    intro n; exact (diffPow_divSteps 1 [7, 27, 41] delta0 n).symm
  have hper : ∀ n, divStep 41 (divStep 27 (divStep 7 (diffPow 1 delta0))) (n + 7749) =
      divStep 41 (divStep 27 (divStep 7 (diffPow 1 delta0))) n + 1 := by
    intro n
    rw [hcomm, hcomm]
    exact triple_period 7 27 41 (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) n
  have htb := triple_bounds_of_period 7749 12629 (2 : ℤ) (3 : ℤ) (by omega)
    (divStep 41 (divStep 27 (divStep 7 (diffPow 1 delta0)))) hper
    (fun r hrlt => by have := hr.2.1 r (by omega); rw [Nat.div_eq_of_lt hrlt] at this; norm_num at this; exact this)
    (fun r hrlt => by have := hr.2.2.1 r (by omega); rw [Nat.div_eq_of_lt hrlt] at this; norm_num at this; exact this)
    (fun n hn1 hn2 => hr.2.2.2 n (by omega) hn1)
  exact ⟨htb.1, hS, htb.2.1, htb.2.2⟩

theorem triple_T5_bounds :
    let f := divStep 35 (divStep 33 (divStep 13 (diffPow 1 delta0)))
    (∀ n, 24724 < n → 0 ≤ f n) ∧
    (∑ k ∈ Finset.range (24724 + 1), max 0 (-f k) ≤ (1520 : ℤ)) ∧
    (∀ n, ((n / 15015 : ℕ) : ℤ) - (2 : ℤ) ≤ f n) ∧
    (∀ n, f n ≤ ((n / 15015 : ℕ) : ℤ) + (3 : ℤ)) := by
  have hr := ladRunTriple_ok [13, 33, 35] 15015 24724 2 3 4096 16 10 1520
    (by omega) (by omega) (by omega) (by norm_num) (by norm_num)
    (by intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl | rfl <;> omega)
    slice_triple_T5
  have heq : divSteps [13, 33, 35] (diffPow 1 delta0) = divStep 35 (divStep 33 (divStep 13 (diffPow 1 delta0))) := rfl
  rw [heq] at hr
  have hS : ∑ k ∈ Finset.range (24724 + 1), max 0 (-divStep 35 (divStep 33 (divStep 13 (diffPow 1 delta0))) k) ≤ (1520 : ℤ) := by
    have hsub : ∑ k ∈ Finset.range (24724 + 1), max 0 (-divStep 35 (divStep 33 (divStep 13 (diffPow 1 delta0))) k) =
        ∑ k ∈ Finset.range (10 * 4096), (if k ≤ 24724 then max 0 (-divStep 35 (divStep 33 (divStep 13 (diffPow 1 delta0))) k) else 0) := by
      rw [← Finset.sum_filter]
      have hf : (Finset.range (10 * 4096)).filter (fun k => k ≤ 24724) = Finset.range (24724 + 1) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hf]
    have h1 := hr.1; norm_num at h1; rw [hsub, ← h1]
  have hcomm : ∀ n, divStep 35 (divStep 33 (divStep 13 (diffPow 1 delta0))) n =
      diff1 (divStep 35 (divStep 33 (divStep 13 delta0))) n := by
    intro n; exact (diffPow_divSteps 1 [13, 33, 35] delta0 n).symm
  have hper : ∀ n, divStep 35 (divStep 33 (divStep 13 (diffPow 1 delta0))) (n + 15015) =
      divStep 35 (divStep 33 (divStep 13 (diffPow 1 delta0))) n + 1 := by
    intro n
    rw [hcomm, hcomm]
    exact triple_period 13 33 35 (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) n
  have htb := triple_bounds_of_period 15015 24724 (2 : ℤ) (3 : ℤ) (by omega)
    (divStep 35 (divStep 33 (divStep 13 (diffPow 1 delta0)))) hper
    (fun r hrlt => by have := hr.2.1 r (by omega); rw [Nat.div_eq_of_lt hrlt] at this; norm_num at this; exact this)
    (fun r hrlt => by have := hr.2.2.1 r (by omega); rw [Nat.div_eq_of_lt hrlt] at this; norm_num at this; exact this)
    (fun n hn1 hn2 => hr.2.2.2 n (by omega) hn1)
  exact ⟨htb.1, hS, htb.2.1, htb.2.2⟩

theorem triple_T6_bounds :
    let f := divStep 43 (divStep 25 (divStep 9 (diffPow 1 delta0)))
    (∀ n, 44291 < n → 0 ≤ f n) ∧
    (∑ k ∈ Finset.range (44291 + 1), max 0 (-f k) ≤ (8564 : ℤ)) ∧
    (∀ n, ((n / 9675 : ℕ) : ℤ) - (5 : ℤ) ≤ f n) ∧
    (∀ n, f n ≤ ((n / 9675 : ℕ) : ℤ) + (6 : ℤ)) := by
  have hr := ladRunTriple_ok [9, 25, 43] 9675 44291 5 6 4096 16 14 8564
    (by omega) (by omega) (by omega) (by norm_num) (by norm_num)
    (by intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl | rfl <;> omega)
    slice_triple_T6
  have heq : divSteps [9, 25, 43] (diffPow 1 delta0) = divStep 43 (divStep 25 (divStep 9 (diffPow 1 delta0))) := rfl
  rw [heq] at hr
  have hS : ∑ k ∈ Finset.range (44291 + 1), max 0 (-divStep 43 (divStep 25 (divStep 9 (diffPow 1 delta0))) k) ≤ (8564 : ℤ) := by
    have hsub : ∑ k ∈ Finset.range (44291 + 1), max 0 (-divStep 43 (divStep 25 (divStep 9 (diffPow 1 delta0))) k) =
        ∑ k ∈ Finset.range (14 * 4096), (if k ≤ 44291 then max 0 (-divStep 43 (divStep 25 (divStep 9 (diffPow 1 delta0))) k) else 0) := by
      rw [← Finset.sum_filter]
      have hf : (Finset.range (14 * 4096)).filter (fun k => k ≤ 44291) = Finset.range (44291 + 1) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hf]
    have h1 := hr.1; norm_num at h1; rw [hsub, ← h1]
  have hcomm : ∀ n, divStep 43 (divStep 25 (divStep 9 (diffPow 1 delta0))) n =
      diff1 (divStep 43 (divStep 25 (divStep 9 delta0))) n := by
    intro n; exact (diffPow_divSteps 1 [9, 25, 43] delta0 n).symm
  have hper : ∀ n, divStep 43 (divStep 25 (divStep 9 (diffPow 1 delta0))) (n + 9675) =
      divStep 43 (divStep 25 (divStep 9 (diffPow 1 delta0))) n + 1 := by
    intro n
    rw [hcomm, hcomm]
    exact triple_period 9 25 43 (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) n
  have htb := triple_bounds_of_period 9675 44291 (5 : ℤ) (6 : ℤ) (by omega)
    (divStep 43 (divStep 25 (divStep 9 (diffPow 1 delta0)))) hper
    (fun r hrlt => by have := hr.2.1 r (by omega); rw [Nat.div_eq_of_lt hrlt] at this; norm_num at this; exact this)
    (fun r hrlt => by have := hr.2.2.1 r (by omega); rw [Nat.div_eq_of_lt hrlt] at this; norm_num at this; exact this)
    (fun n hn1 hn2 => hr.2.2.2 n (by omega) hn1)
  exact ⟨htb.1, hS, htb.2.1, htb.2.2⟩

theorem triple_T7_bounds :
    let f := divStep 45 (divStep 23 (divStep 11 (diffPow 1 delta0)))
    (∀ n, 9822 < n → 0 ≤ f n) ∧
    (∑ k ∈ Finset.range (9822 + 1), max 0 (-f k) ≤ (825 : ℤ)) ∧
    (∀ n, ((n / 11385 : ℕ) : ℤ) - (1 : ℤ) ≤ f n) ∧
    (∀ n, f n ≤ ((n / 11385 : ℕ) : ℤ) + (2 : ℤ)) := by
  have hr := ladRunTriple_ok [11, 23, 45] 11385 9822 1 2 4096 16 6 825
    (by omega) (by omega) (by omega) (by norm_num) (by norm_num)
    (by intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl | rfl <;> omega)
    slice_triple_T7
  have heq : divSteps [11, 23, 45] (diffPow 1 delta0) = divStep 45 (divStep 23 (divStep 11 (diffPow 1 delta0))) := rfl
  rw [heq] at hr
  have hS : ∑ k ∈ Finset.range (9822 + 1), max 0 (-divStep 45 (divStep 23 (divStep 11 (diffPow 1 delta0))) k) ≤ (825 : ℤ) := by
    have hsub : ∑ k ∈ Finset.range (9822 + 1), max 0 (-divStep 45 (divStep 23 (divStep 11 (diffPow 1 delta0))) k) =
        ∑ k ∈ Finset.range (6 * 4096), (if k ≤ 9822 then max 0 (-divStep 45 (divStep 23 (divStep 11 (diffPow 1 delta0))) k) else 0) := by
      rw [← Finset.sum_filter]
      have hf : (Finset.range (6 * 4096)).filter (fun k => k ≤ 9822) = Finset.range (9822 + 1) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hf]
    have h1 := hr.1; norm_num at h1; rw [hsub, ← h1]
  have hcomm : ∀ n, divStep 45 (divStep 23 (divStep 11 (diffPow 1 delta0))) n =
      diff1 (divStep 45 (divStep 23 (divStep 11 delta0))) n := by
    intro n; exact (diffPow_divSteps 1 [11, 23, 45] delta0 n).symm
  have hper : ∀ n, divStep 45 (divStep 23 (divStep 11 (diffPow 1 delta0))) (n + 11385) =
      divStep 45 (divStep 23 (divStep 11 (diffPow 1 delta0))) n + 1 := by
    intro n
    rw [hcomm, hcomm]
    exact triple_period 11 23 45 (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) n
  have htb := triple_bounds_of_period 11385 9822 (1 : ℤ) (2 : ℤ) (by omega)
    (divStep 45 (divStep 23 (divStep 11 (diffPow 1 delta0)))) hper
    (fun r hrlt => by have := hr.2.1 r (by omega); rw [Nat.div_eq_of_lt hrlt] at this; norm_num at this; exact this)
    (fun r hrlt => by have := hr.2.2.1 r (by omega); rw [Nat.div_eq_of_lt hrlt] at this; norm_num at this; exact this)
    (fun n hn1 hn2 => hr.2.2.2 n (by omega) hn1)
  exact ⟨htb.1, hS, htb.2.1, htb.2.2⟩
