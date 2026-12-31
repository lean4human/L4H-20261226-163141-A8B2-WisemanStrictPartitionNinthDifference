import PA8B2.Checker
import PA8B2.TripleConv
import PA8B2.TailProof
import PA8B2.BlockCheck
import PA8B2.BlockBridge
import PA8B2.AssembleTriples
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import PA8B2.Slices.PairG0
import PA8B2.Slices.PairG1
import PA8B2.Slices.PairG2
import PA8B2.Slices.PairG3

theorem pair_G0_bounds :
    let g := divSteps [3, 31, 37, 17, 21, 47] (diffPow 2 delta0)
    (∀ m, 2101 < m → 0 ≤ g m) ∧
    (∑ k ∈ Finset.range (2101 + 1), max 0 (-g k) ≤ (3513 : ℤ)) ∧
    (∀ m, 4 * (57736539 : ℤ) * g m ≤ ((m : ℤ) + (84322 : ℤ)) ^ 3) ∧
    (∀ m : ℕ, 6000 ≤ m → ((m : ℤ) - 6000) ^ 3 ≤ 48 * (57736539 : ℤ) * g m) := by
  have hr := ladRunPair_ok [3, 31, 37, 17, 21, 47] 57736539 84322 2101 4096 32 512 43 3513
    (by omega) (by omega) (by omega) (by norm_num) (by norm_num)
    (by intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
    slice_pair_G0
  have hS : ∑ k ∈ Finset.range (2101 + 1), max 0 (-divSteps [3, 31, 37, 17, 21, 47] (diffPow 2 delta0) k) ≤ (3513 : ℤ) := by
    have hsub : ∑ k ∈ Finset.range (2101 + 1), max 0 (-divSteps [3, 31, 37, 17, 21, 47] (diffPow 2 delta0) k) =
        ∑ k ∈ Finset.range (43 * 4096), (if k ≤ 2101 then max 0 (-divSteps [3, 31, 37, 17, 21, 47] (diffPow 2 delta0) k) else 0) := by
      rw [← Finset.sum_filter]
      have hf : (Finset.range (43 * 4096)).filter (fun k => k ≤ 2101) = Finset.range (2101 + 1) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hf]
    have h1 := hr.1; norm_num at h1; rw [hsub, ← h1]
  have hconv : divSteps [3, 31, 37, 17, 21, 47] (diffPow 2 delta0) =
      conv (divStep 37 (divStep 31 (divStep 3 (diffPow 1 delta0))))
           (divStep 47 (divStep 21 (divStep 17 (diffPow 1 delta0)))) := by
    funext m
    have h1 := (conv_divSteps_both [3, 31, 37] [17, 21, 47] (diffPow 1 delta0) (diffPow 1 delta0) m).symm
    have h2 : conv (diffPow 1 delta0) (diffPow 1 delta0) = diffPow 2 delta0 := by
      funext n
      have hcd : conv delta0 delta0 = delta0 := funext (conv_delta0_left delta0)
      rw [conv_diffPow_both 1 1 delta0 delta0 n, hcd]
    rw [h2] at h1; simpa [divSteps] using h1
  have halg : ∀ m : ℕ, 172570 ≤ m →
      6 * ((m : ℤ) - 6000) ^ 3 +
        288 * ((1995 : ℤ) * (3441 : ℤ) * ((m : ℤ) + (16779 : ℤ) * (4 : ℤ)) + (5200 : ℤ) * (16779 : ℤ) * ((m : ℤ) + (3441 : ℤ) * (5 : ℤ))) ≤
      48 * (((m - 17205 - 67116 : ℕ) : ℤ) * (((m - 17205 - 67116 : ℕ) : ℤ) - 1) * (((m - 17205 - 67116 : ℕ) : ℤ) + 1)) := by
    intro m hm
    set t : ℤ := (m : ℤ) - (172570 : ℤ)
    have ht : 0 ≤ t := by omega
    have hm_eq : (m : ℤ) = (172570 : ℤ) + t := by omega
    have hd_eq : ((m - 17205 - 67116 : ℕ) : ℤ) = (88249 : ℤ) + t := by omega
    rw [hd_eq, hm_eq]
    have hdiff : 48 * (((88249 : ℤ) + t) * (((88249 : ℤ) + t) - 1) * (((88249 : ℤ) + t) + 1)) -
        (6 * (((172570 : ℤ) + t) - 6000) ^ 3 +
          288 * ((1995 : ℤ) * (3441 : ℤ) * (((172570 : ℤ) + t) + (16779 : ℤ) * (4 : ℤ)) + (5200 : ℤ) * (16779 : ℤ) * (((172570 : ℤ) + t) + (3441 : ℤ) * (5 : ℤ)))) =
        (17055047695440 : ℤ) + (594930124536 : ℤ) * t + (9709596 : ℤ) * t ^ 2 + (42 : ℤ) * t ^ 3 := by ring
    have hpos : (0 : ℤ) ≤ (17055047695440 : ℤ) + (594930124536 : ℤ) * t + (9709596 : ℤ) * t ^ 2 + (42 : ℤ) * t ^ 3 := by positivity
    linarith
  have ht1 := triple_T0_bounds
  have ht2 := triple_T1_bounds
  have hpt := pair_tail_bound _ _ 3441 16779 11030 44116 17205 67116 2101 172570 (1995 : ℤ) (5200 : ℤ) (4 : ℤ) (3 : ℤ) (5 : ℤ) (4 : ℤ)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    ht1.1 ht2.1 ht1.2.1 ht2.2.1 ht1.2.2.1 ht2.2.2.1 ht1.2.2.2 ht2.2.2.2
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) halg
    (by rw [← hconv]; intro m hm1 hm2; exact hr.2.1 m (by omega) hm1)
    (by rw [← hconv]; intro m hm; have := hr.2.2.1 m (by omega); norm_num at this; ring_nf at this ⊢; linarith)
    (by rw [← hconv]; intro m h1 h2; have := hr.2.2.2 m (by omega) h1; norm_num at this; ring_nf at this ⊢; linarith)
  rw [← hconv] at hpt
  refine ⟨hpt.1, hS, ?_, ?_⟩
  · intro m; have := hpt.2.1 m; push_cast at this; linarith
  · intro m hm; have := hpt.2.2 m hm; push_cast at this; linarith

theorem pair_G1_bounds :
    let g := divSteps [5, 29, 39, 15, 19, 49] (diffPow 2 delta0)
    (∀ m, 3673 < m → 0 ≤ g m) ∧
    (∑ k ∈ Finset.range (3673 + 1), max 0 (-g k) ≤ (22161 : ℤ)) ∧
    (∀ m, 4 * (78972075 : ℤ) * g m ≤ ((m : ℤ) + (106411 : ℤ)) ^ 3) ∧
    (∀ m : ℕ, 6000 ≤ m → ((m : ℤ) - 6000) ^ 3 ≤ 48 * (78972075 : ℤ) * g m) := by
  have hr := ladRunPair_ok [5, 29, 39, 15, 19, 49] 78972075 106411 3673 4096 32 512 54 22161
    (by omega) (by omega) (by omega) (by norm_num) (by norm_num)
    (by intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
    slice_pair_G1
  have hS : ∑ k ∈ Finset.range (3673 + 1), max 0 (-divSteps [5, 29, 39, 15, 19, 49] (diffPow 2 delta0) k) ≤ (22161 : ℤ) := by
    have hsub : ∑ k ∈ Finset.range (3673 + 1), max 0 (-divSteps [5, 29, 39, 15, 19, 49] (diffPow 2 delta0) k) =
        ∑ k ∈ Finset.range (54 * 4096), (if k ≤ 3673 then max 0 (-divSteps [5, 29, 39, 15, 19, 49] (diffPow 2 delta0) k) else 0) := by
      rw [← Finset.sum_filter]
      have hf : (Finset.range (54 * 4096)).filter (fun k => k ≤ 3673) = Finset.range (3673 + 1) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hf]
    have h1 := hr.1; norm_num at h1; rw [hsub, ← h1]
  have hconv : divSteps [5, 29, 39, 15, 19, 49] (diffPow 2 delta0) =
      conv (divStep 39 (divStep 29 (divStep 5 (diffPow 1 delta0))))
           (divStep 49 (divStep 19 (divStep 15 (diffPow 1 delta0)))) := by
    funext m
    have h1 := (conv_divSteps_both [5, 29, 39] [15, 19, 49] (diffPow 1 delta0) (diffPow 1 delta0) m).symm
    have h2 : conv (diffPow 1 delta0) (diffPow 1 delta0) = diffPow 2 delta0 := by
      funext n
      have hcd : conv delta0 delta0 = delta0 := funext (conv_delta0_left delta0)
      rw [conv_diffPow_both 1 1 delta0 delta0 n, hcd]
    rw [h2] at h1; simpa [divSteps] using h1
  have halg : ∀ m : ℕ, 219240 ≤ m →
      6 * ((m : ℤ) - 6000) ^ 3 +
        288 * ((1820 : ℤ) * (5655 : ℤ) * ((m : ℤ) + (13965 : ℤ) * (6 : ℤ)) + (10120 : ℤ) * (13965 : ℤ) * ((m : ℤ) + (5655 : ℤ) * (4 : ℤ))) ≤
      48 * (((m - 22620 - 83790 : ℕ) : ℤ) * (((m - 22620 - 83790 : ℕ) : ℤ) - 1) * (((m - 22620 - 83790 : ℕ) : ℤ) + 1)) := by
    intro m hm
    set t : ℤ := (m : ℤ) - (219240 : ℤ)
    have ht : 0 ≤ t := by omega
    have hm_eq : (m : ℤ) = (219240 : ℤ) + t := by omega
    have hd_eq : ((m - 22620 - 83790 : ℕ) : ℤ) = (112830 : ℤ) + t := by omega
    rw [hd_eq, hm_eq]
    have hdiff : 48 * (((112830 : ℤ) + t) * (((112830 : ℤ) + t) - 1) * (((112830 : ℤ) + t) + 1)) -
        (6 * (((219240 : ℤ) + t) - 6000) ^ 3 +
          288 * ((1820 : ℤ) * (5655 : ℤ) * (((219240 : ℤ) + t) + (13965 : ℤ) * (6 : ℤ)) + (10120 : ℤ) * (13965 : ℤ) * (((219240 : ℤ) + t) + (5655 : ℤ) * (4 : ℤ)))) =
        (26780459528160 : ℤ) + (971058369552 : ℤ) * t + (12409200 : ℤ) * t ^ 2 + (42 : ℤ) * t ^ 3 := by ring
    have hpos : (0 : ℤ) ≤ (26780459528160 : ℤ) + (971058369552 : ℤ) * t + (12409200 : ℤ) * t ^ 2 + (42 : ℤ) * t ^ 3 := by positivity
    linarith
  have ht1 := triple_T2_bounds
  have ht2 := triple_T3_bounds
  have hpt := pair_tail_bound _ _ 5655 13965 12871 57821 22620 83790 3673 219240 (1820 : ℤ) (10120 : ℤ) (3 : ℤ) (5 : ℤ) (4 : ℤ) (6 : ℤ)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    ht1.1 ht2.1 ht1.2.1 ht2.2.1 ht1.2.2.1 ht2.2.2.1 ht1.2.2.2 ht2.2.2.2
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) halg
    (by rw [← hconv]; intro m hm1 hm2; exact hr.2.1 m (by omega) hm1)
    (by rw [← hconv]; intro m hm; have := hr.2.2.1 m (by omega); norm_num at this; ring_nf at this ⊢; linarith)
    (by rw [← hconv]; intro m h1 h2; have := hr.2.2.2 m (by omega) h1; norm_num at this; ring_nf at this ⊢; linarith)
  rw [← hconv] at hpt
  refine ⟨hpt.1, hS, ?_, ?_⟩
  · intro m; have := hpt.2.1 m; push_cast at this; linarith
  · intro m hm; have := hpt.2.2 m hm; push_cast at this; linarith

theorem pair_G2_bounds :
    let g := divSteps [7, 27, 41, 13, 33, 35] (diffPow 2 delta0)
    (∀ m, 2460 < m → 0 ≤ g m) ∧
    (∑ k ∈ Finset.range (2460 + 1), max 0 (-g k) ≤ (3693 : ℤ)) ∧
    (∀ m, 4 * (116351235 : ℤ) * g m ≤ ((m : ℤ) + (68293 : ℤ)) ^ 3) ∧
    (∀ m : ℕ, 6000 ≤ m → ((m : ℤ) - 6000) ^ 3 ≤ 48 * (116351235 : ℤ) * g m) := by
  have hr := ladRunPair_ok [7, 27, 41, 13, 33, 35] 116351235 68293 2460 4096 32 512 34 3693
    (by omega) (by omega) (by omega) (by norm_num) (by norm_num)
    (by intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
    slice_pair_G2
  have hS : ∑ k ∈ Finset.range (2460 + 1), max 0 (-divSteps [7, 27, 41, 13, 33, 35] (diffPow 2 delta0) k) ≤ (3693 : ℤ) := by
    have hsub : ∑ k ∈ Finset.range (2460 + 1), max 0 (-divSteps [7, 27, 41, 13, 33, 35] (diffPow 2 delta0) k) =
        ∑ k ∈ Finset.range (34 * 4096), (if k ≤ 2460 then max 0 (-divSteps [7, 27, 41, 13, 33, 35] (diffPow 2 delta0) k) else 0) := by
      rw [← Finset.sum_filter]
      have hf : (Finset.range (34 * 4096)).filter (fun k => k ≤ 2460) = Finset.range (2460 + 1) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hf]
    have h1 := hr.1; norm_num at h1; rw [hsub, ← h1]
  have hconv : divSteps [7, 27, 41, 13, 33, 35] (diffPow 2 delta0) =
      conv (divStep 41 (divStep 27 (divStep 7 (diffPow 1 delta0))))
           (divStep 35 (divStep 33 (divStep 13 (diffPow 1 delta0)))) := by
    funext m
    have h1 := (conv_divSteps_both [7, 27, 41] [13, 33, 35] (diffPow 1 delta0) (diffPow 1 delta0) m).symm
    have h2 : conv (diffPow 1 delta0) (diffPow 1 delta0) = diffPow 2 delta0 := by
      funext n
      have hcd : conv delta0 delta0 = delta0 := funext (conv_delta0_left delta0)
      rw [conv_diffPow_both 1 1 delta0 delta0 n, hcd]
    rw [h2] at h1; simpa [divSteps] using h1
  have halg : ∀ m : ℕ, 135792 ≤ m →
      6 * ((m : ℤ) - 6000) ^ 3 +
        288 * ((1449 : ℤ) * (7749 : ℤ) * ((m : ℤ) + (15015 : ℤ) * (3 : ℤ)) + (1520 : ℤ) * (15015 : ℤ) * ((m : ℤ) + (7749 : ℤ) * (3 : ℤ))) ≤
      48 * (((m - 23247 - 45045 : ℕ) : ℤ) * (((m - 23247 - 45045 : ℕ) : ℤ) - 1) * (((m - 23247 - 45045 : ℕ) : ℤ) + 1)) := by
    intro m hm
    set t : ℤ := (m : ℤ) - (135792 : ℤ)
    have ht : 0 ≤ t := by omega
    have hm_eq : (m : ℤ) = (135792 : ℤ) + t := by omega
    have hd_eq : ((m - 23247 - 45045 : ℕ) : ℤ) = (67500 : ℤ) + t := by omega
    rw [hd_eq, hm_eq]
    have hdiff : 48 * (((67500 : ℤ) + t) * (((67500 : ℤ) + t) - 1) * (((67500 : ℤ) + t) + 1)) -
        (6 * (((135792 : ℤ) + t) - 6000) ^ 3 +
          288 * ((1449 : ℤ) * (7749 : ℤ) * (((135792 : ℤ) + t) + (15015 : ℤ) * (3 : ℤ)) + (1520 : ℤ) * (15015 : ℤ) * (((135792 : ℤ) + t) + (7749 : ℤ) * (3 : ℤ)))) =
        (13282636538016 : ℤ) + (343065944112 : ℤ) * t + (7383744 : ℤ) * t ^ 2 + (42 : ℤ) * t ^ 3 := by ring
    have hpos : (0 : ℤ) ≤ (13282636538016 : ℤ) + (343065944112 : ℤ) * t + (7383744 : ℤ) * t ^ 2 + (42 : ℤ) * t ^ 3 := by positivity
    linarith
  have ht1 := triple_T4_bounds
  have ht2 := triple_T5_bounds
  have hpt := pair_tail_bound _ _ 7749 15015 12629 24724 23247 45045 2460 135792 (1449 : ℤ) (1520 : ℤ) (2 : ℤ) (2 : ℤ) (3 : ℤ) (3 : ℤ)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    ht1.1 ht2.1 ht1.2.1 ht2.2.1 ht1.2.2.1 ht2.2.2.1 ht1.2.2.2 ht2.2.2.2
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) halg
    (by rw [← hconv]; intro m hm1 hm2; exact hr.2.1 m (by omega) hm1)
    (by rw [← hconv]; intro m hm; have := hr.2.2.1 m (by omega); norm_num at this; ring_nf at this ⊢; linarith)
    (by rw [← hconv]; intro m h1 h2; have := hr.2.2.2 m (by omega) h1; norm_num at this; ring_nf at this ⊢; linarith)
  rw [← hconv] at hpt
  refine ⟨hpt.1, hS, ?_, ?_⟩
  · intro m; have := hpt.2.1 m; push_cast at this; linarith
  · intro m hm; have := hpt.2.2 m hm; push_cast at this; linarith

theorem pair_G3_bounds :
    let g := divSteps [9, 25, 43, 11, 23, 45] (diffPow 2 delta0)
    (∀ m, 5422 < m → 0 ≤ g m) ∧
    (∑ k ∈ Finset.range (5422 + 1), max 0 (-g k) ≤ (89853 : ℤ)) ∧
    (∀ m, 4 * (110149875 : ℤ) * g m ≤ ((m : ℤ) + (80821 : ℤ)) ^ 3) ∧
    (∀ m : ℕ, 6000 ≤ m → ((m : ℤ) - 6000) ^ 3 ≤ 48 * (110149875 : ℤ) * g m) := by
  have hr := ladRunPair_ok [9, 25, 43, 11, 23, 45] 110149875 80821 5422 4096 32 512 41 89853
    (by omega) (by omega) (by omega) (by norm_num) (by norm_num)
    (by intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
    slice_pair_G3
  have hS : ∑ k ∈ Finset.range (5422 + 1), max 0 (-divSteps [9, 25, 43, 11, 23, 45] (diffPow 2 delta0) k) ≤ (89853 : ℤ) := by
    have hsub : ∑ k ∈ Finset.range (5422 + 1), max 0 (-divSteps [9, 25, 43, 11, 23, 45] (diffPow 2 delta0) k) =
        ∑ k ∈ Finset.range (41 * 4096), (if k ≤ 5422 then max 0 (-divSteps [9, 25, 43, 11, 23, 45] (diffPow 2 delta0) k) else 0) := by
      rw [← Finset.sum_filter]
      have hf : (Finset.range (41 * 4096)).filter (fun k => k ≤ 5422) = Finset.range (5422 + 1) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hf]
    have h1 := hr.1; norm_num at h1; rw [hsub, ← h1]
  have hconv : divSteps [9, 25, 43, 11, 23, 45] (diffPow 2 delta0) =
      conv (divStep 43 (divStep 25 (divStep 9 (diffPow 1 delta0))))
           (divStep 45 (divStep 23 (divStep 11 (diffPow 1 delta0)))) := by
    funext m
    have h1 := (conv_divSteps_both [9, 25, 43] [11, 23, 45] (diffPow 1 delta0) (diffPow 1 delta0) m).symm
    have h2 : conv (diffPow 1 delta0) (diffPow 1 delta0) = diffPow 2 delta0 := by
      funext n
      have hcd : conv delta0 delta0 = delta0 := funext (conv_delta0_left delta0)
      rw [conv_diffPow_both 1 1 delta0 delta0 n, hcd]
    rw [h2] at h1; simpa [divSteps] using h1
  have halg : ∀ m : ℕ, 166060 ≤ m →
      6 * ((m : ℤ) - 6000) ^ 3 +
        288 * ((8564 : ℤ) * (9675 : ℤ) * ((m : ℤ) + (11385 : ℤ) * (2 : ℤ)) + (825 : ℤ) * (11385 : ℤ) * ((m : ℤ) + (9675 : ℤ) * (6 : ℤ))) ≤
      48 * (((m - 58050 - 22770 : ℕ) : ℤ) * (((m - 58050 - 22770 : ℕ) : ℤ) - 1) * (((m - 58050 - 22770 : ℕ) : ℤ) + 1)) := by
    intro m hm
    set t : ℤ := (m : ℤ) - (166060 : ℤ)
    have ht : 0 ≤ t := by omega
    have hm_eq : (m : ℤ) = (166060 : ℤ) + t := by omega
    have hd_eq : ((m - 58050 - 22770 : ℕ) : ℤ) = (85240 : ℤ) + t := by omega
    rw [hd_eq, hm_eq]
    have hdiff : 48 * (((85240 : ℤ) + t) * (((85240 : ℤ) + t) - 1) * (((85240 : ℤ) + t) + 1)) -
        (6 * (((166060 : ℤ) + t) - 6000) ^ 3 +
          288 * ((8564 : ℤ) * (9675 : ℤ) * (((166060 : ℤ) + t) + (11385 : ℤ) * (2 : ℤ)) + (825 : ℤ) * (11385 : ℤ) * (((166060 : ℤ) + t) + (9675 : ℤ) * (6 : ℤ)))) =
        (12509501436480 : ℤ) + (558570023952 : ℤ) * t + (9393480 : ℤ) * t ^ 2 + (42 : ℤ) * t ^ 3 := by ring
    have hpos : (0 : ℤ) ≤ (12509501436480 : ℤ) + (558570023952 : ℤ) * t + (9393480 : ℤ) * t ^ 2 + (42 : ℤ) * t ^ 3 := by positivity
    linarith
  have ht1 := triple_T6_bounds
  have ht2 := triple_T7_bounds
  have hpt := pair_tail_bound _ _ 9675 11385 44291 9822 58050 22770 5422 166060 (8564 : ℤ) (825 : ℤ) (5 : ℤ) (1 : ℤ) (6 : ℤ) (2 : ℤ)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    ht1.1 ht2.1 ht1.2.1 ht2.2.1 ht1.2.2.1 ht2.2.2.1 ht1.2.2.2 ht2.2.2.2
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) halg
    (by rw [← hconv]; intro m hm1 hm2; exact hr.2.1 m (by omega) hm1)
    (by rw [← hconv]; intro m hm; have := hr.2.2.1 m (by omega); norm_num at this; ring_nf at this ⊢; linarith)
    (by rw [← hconv]; intro m h1 h2; have := hr.2.2.2 m (by omega) h1; norm_num at this; ring_nf at this ⊢; linarith)
  rw [← hconv] at hpt
  refine ⟨hpt.1, hS, ?_, ?_⟩
  · intro m; have := hpt.2.1 m; push_cast at this; linarith
  · intro m hm; have := hpt.2.2 m hm; push_cast at this; linarith
