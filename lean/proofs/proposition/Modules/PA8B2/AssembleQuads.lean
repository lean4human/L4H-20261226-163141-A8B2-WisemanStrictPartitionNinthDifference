import PA8B2.Checker
import PA8B2.TripleConv
import PA8B2.TailProof
import PA8B2.BlockCheck
import PA8B2.BlockBridge
import PA8B2.AssemblePairs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import PA8B2.Slices.QuadH0
import PA8B2.Slices.QuadH1

theorem quad_H0_bounds :
    let h := divSteps [3, 31, 37, 17, 21, 47, 5, 29, 39, 15, 19, 49] (diffPow 4 delta0)
    (∀ m, 1701 < m → 0 ≤ h m) ∧
    (∑ k ∈ Finset.range (1701 + 1), max 0 (-h k) ≤ (482438 : ℤ)) ∧
    (∀ m, 1024 * (4559574288148425 : ℤ) * h m ≤ ((m : ℤ) + (190734 : ℤ)) ^ 7) ∧
    (∀ m : ℕ, 3000 ≤ m → ((m : ℤ) - 3000) ^ 7 ≤ 3000000 * (4559574288148425 : ℤ) * h m) := by
  have hr := ladRunQuad_ok [3, 31, 37, 17, 21, 47, 5, 29, 39, 15, 19, 49] 4559574288148425 190734 1701 4096 80 512 19 482438
    (by omega) (by omega) (by omega) (by norm_num) (by norm_num)
    (by intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
    slice_quad_H0
  have hS : ∑ k ∈ Finset.range (1701 + 1), max 0 (-divSteps [3, 31, 37, 17, 21, 47, 5, 29, 39, 15, 19, 49] (diffPow 4 delta0) k) ≤ (482438 : ℤ) := by
    have hsub : ∑ k ∈ Finset.range (1701 + 1), max 0 (-divSteps [3, 31, 37, 17, 21, 47, 5, 29, 39, 15, 19, 49] (diffPow 4 delta0) k) =
        ∑ k ∈ Finset.range (19 * 4096), (if k ≤ 1701 then max 0 (-divSteps [3, 31, 37, 17, 21, 47, 5, 29, 39, 15, 19, 49] (diffPow 4 delta0) k) else 0) := by
      rw [← Finset.sum_filter]
      have hf : (Finset.range (19 * 4096)).filter (fun k => k ≤ 1701) = Finset.range (1701 + 1) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hf]
    have h1 := hr.1; norm_num at h1; rw [hsub, ← h1]
  have hconv : divSteps [3, 31, 37, 17, 21, 47, 5, 29, 39, 15, 19, 49] (diffPow 4 delta0) = conv (divSteps [3, 31, 37, 17, 21, 47] (diffPow 2 delta0)) (divSteps [5, 29, 39, 15, 19, 49] (diffPow 2 delta0)) := by
    funext m
    have h1 := (conv_divSteps_both [3, 31, 37, 17, 21, 47] [5, 29, 39, 15, 19, 49] (diffPow 2 delta0) (diffPow 2 delta0) m).symm
    have h2 : conv (diffPow 2 delta0) (diffPow 2 delta0) = diffPow 4 delta0 := by
      funext n
      have hcd : conv delta0 delta0 = delta0 := funext (conv_delta0_left delta0)
      rw [conv_diffPow_both 2 2 delta0 delta0 n, hcd]
    rw [h2] at h1; exact h1
  have halg : ∀ m : ℕ, 75400 ≤ m →
      4 * 320 * 48 * 48 * ((m : ℤ) - 3000) ^ 7 +
        320 * 48 * 48 * 3000000 * ((3513 : ℤ) * (57736539 : ℤ) * ((m : ℤ) + (106411 : ℤ)) ^ 3 + (22161 : ℤ) * (78972075 : ℤ) * ((m : ℤ) + (84322 : ℤ)) ^ 3) ≤
      4 * 3000000 * ((m - 12000 : ℕ) : ℤ) ^ 7 := by
    intro m hm
    set t : ℤ := (m : ℤ) - (75400 : ℤ)
    have ht : 0 ≤ t := by omega
    have hm_eq : (m : ℤ) = (75400 : ℤ) + t := by omega
    have hd_eq : ((m - 12000 : ℕ) : ℤ) = (63400 : ℤ) + t := by omega
    rw [hd_eq, hm_eq]
    have hdiff : 4 * 3000000 * ((63400 : ℤ) + t) ^ 7 -
        (4 * 320 * 48 * 48 * (((75400 : ℤ) + t) - 3000) ^ 7 +
          320 * 48 * 48 * 3000000 * ((3513 : ℤ) * (57736539 : ℤ) * (((75400 : ℤ) + t) + (106411 : ℤ)) ^ 3 + (22161 : ℤ) * (78972075 : ℤ) * (((75400 : ℤ) + t) + (84322 : ℤ)) ^ 3)) =
        (188756686479339647498889964830720000000 : ℤ) + (2141323293769727644090400194560000000 : ℤ) * t + (132837185451559969793064960000000 : ℤ) * t ^ 2 + (3945507040530957189120000000 : ℤ) * t ^ 3 + (67860803857459200000000 : ℤ) * t ^ 4 + (688298955724800000 : ℤ) * t ^ 5 + (3830985984000 : ℤ) * t ^ 6 + (9050880 : ℤ) * t ^ 7 := by ring
    have hpos : (0 : ℤ) ≤ (188756686479339647498889964830720000000 : ℤ) + (2141323293769727644090400194560000000 : ℤ) * t + (132837185451559969793064960000000 : ℤ) * t ^ 2 + (3945507040530957189120000000 : ℤ) * t ^ 3 + (67860803857459200000000 : ℤ) * t ^ 4 + (688298955724800000 : ℤ) * t ^ 5 + (3830985984000 : ℤ) * t ^ 6 + (9050880 : ℤ) * t ^ 7 := by positivity
    linarith
  have hp1 := pair_G0_bounds
  have hp2 := pair_G1_bounds
  have hqt := quad_tail_bound _ _ 57736539 78972075 2101 3673 1701 75400 (3513 : ℤ) (22161 : ℤ) (84322 : ℤ) (106411 : ℤ)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    hp1.1 hp2.1 hp1.2.1 hp2.2.1 hp1.2.2.1 hp2.2.2.1 hp1.2.2.2 hp2.2.2.2
    (by omega) (by omega) (by omega) halg
    (by rw [← hconv]; intro m hm1 hm2; exact hr.2.1 m (by omega) hm1)
    (by rw [← hconv]; intro m hm; have := hr.2.2.1 m (by omega); norm_num at this; ring_nf at this ⊢; linarith)
    (by rw [← hconv]; intro m h1 h2; have := hr.2.2.2 m (by omega) h1; norm_num at this; ring_nf at this ⊢; linarith)
  rw [← hconv] at hqt
  refine ⟨hqt.1, hS, ?_, ?_⟩
  · intro m; have := hqt.2.1 m; push_cast at this; linarith
  · intro m hm; have := hqt.2.2 m hm; push_cast at this; linarith

theorem quad_H1_bounds :
    let h := divSteps [7, 27, 41, 13, 33, 35, 9, 25, 43, 11, 23, 45] (diffPow 4 delta0)
    (∀ m, 2146 < m → 0 ≤ h m) ∧
    (∑ k ∈ Finset.range (2146 + 1), max 0 (-h k) ≤ (568938 : ℤ)) ∧
    (∀ m, 1024 * (12816073991345625 : ℤ) * h m ≤ ((m : ℤ) + (149115 : ℤ)) ^ 7) ∧
    (∀ m : ℕ, 3000 ≤ m → ((m : ℤ) - 3000) ^ 7 ≤ 3000000 * (12816073991345625 : ℤ) * h m) := by
  have hr := ladRunQuad_ok [7, 27, 41, 13, 33, 35, 9, 25, 43, 11, 23, 45] 12816073991345625 149115 2146 4096 80 512 22 568938
    (by omega) (by omega) (by omega) (by norm_num) (by norm_num)
    (by intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
    slice_quad_H1
  have hS : ∑ k ∈ Finset.range (2146 + 1), max 0 (-divSteps [7, 27, 41, 13, 33, 35, 9, 25, 43, 11, 23, 45] (diffPow 4 delta0) k) ≤ (568938 : ℤ) := by
    have hsub : ∑ k ∈ Finset.range (2146 + 1), max 0 (-divSteps [7, 27, 41, 13, 33, 35, 9, 25, 43, 11, 23, 45] (diffPow 4 delta0) k) =
        ∑ k ∈ Finset.range (22 * 4096), (if k ≤ 2146 then max 0 (-divSteps [7, 27, 41, 13, 33, 35, 9, 25, 43, 11, 23, 45] (diffPow 4 delta0) k) else 0) := by
      rw [← Finset.sum_filter]
      have hf : (Finset.range (22 * 4096)).filter (fun k => k ≤ 2146) = Finset.range (2146 + 1) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hf]
    have h1 := hr.1; norm_num at h1; rw [hsub, ← h1]
  have hconv : divSteps [7, 27, 41, 13, 33, 35, 9, 25, 43, 11, 23, 45] (diffPow 4 delta0) = conv (divSteps [7, 27, 41, 13, 33, 35] (diffPow 2 delta0)) (divSteps [9, 25, 43, 11, 23, 45] (diffPow 2 delta0)) := by
    funext m
    have h1 := (conv_divSteps_both [7, 27, 41, 13, 33, 35] [9, 25, 43, 11, 23, 45] (diffPow 2 delta0) (diffPow 2 delta0) m).symm
    have h2 : conv (diffPow 2 delta0) (diffPow 2 delta0) = diffPow 4 delta0 := by
      funext n
      have hcd : conv delta0 delta0 = delta0 := funext (conv_delta0_left delta0)
      rw [conv_diffPow_both 2 2 delta0 delta0 n, hcd]
    rw [h2] at h1; exact h1
  have halg : ∀ m : ℕ, 89000 ≤ m →
      4 * 320 * 48 * 48 * ((m : ℤ) - 3000) ^ 7 +
        320 * 48 * 48 * 3000000 * ((3693 : ℤ) * (116351235 : ℤ) * ((m : ℤ) + (80821 : ℤ)) ^ 3 + (89853 : ℤ) * (110149875 : ℤ) * ((m : ℤ) + (68293 : ℤ)) ^ 3) ≤
      4 * 3000000 * ((m - 12000 : ℕ) : ℤ) ^ 7 := by
    intro m hm
    set t : ℤ := (m : ℤ) - (89000 : ℤ)
    have ht : 0 ≤ t := by omega
    have hm_eq : (m : ℤ) = (89000 : ℤ) + t := by omega
    have hd_eq : ((m - 12000 : ℕ) : ℤ) = (77000 : ℤ) + t := by omega
    rw [hd_eq, hm_eq]
    have hdiff : 4 * 3000000 * ((77000 : ℤ) + t) ^ 7 -
        (4 * 320 * 48 * 48 * (((89000 : ℤ) + t) - 3000) ^ 7 +
          320 * 48 * 48 * 3000000 * ((3693 : ℤ) * (116351235 : ℤ) * (((89000 : ℤ) + t) + (80821 : ℤ)) ^ 3 + (89853 : ℤ) * (110149875 : ℤ) * (((89000 : ℤ) + t) + (68293 : ℤ)) ^ 3)) =
        (127698476474002288752796810444800000000 : ℤ) + (7448593829541955477949249126400000000 : ℤ) * t + (379952799213186354607718400000000 : ℤ) * t ^ 2 + (9095261121643635916800000000 : ℤ) * t ^ 3 + (126090668524800000000000 : ℤ) * t ^ 4 + (1036062478080000000 : ℤ) * t ^ 5 + (4692629760000 : ℤ) * t ^ 6 + (9050880 : ℤ) * t ^ 7 := by ring
    have hpos : (0 : ℤ) ≤ (127698476474002288752796810444800000000 : ℤ) + (7448593829541955477949249126400000000 : ℤ) * t + (379952799213186354607718400000000 : ℤ) * t ^ 2 + (9095261121643635916800000000 : ℤ) * t ^ 3 + (126090668524800000000000 : ℤ) * t ^ 4 + (1036062478080000000 : ℤ) * t ^ 5 + (4692629760000 : ℤ) * t ^ 6 + (9050880 : ℤ) * t ^ 7 := by positivity
    linarith
  have hp1 := pair_G2_bounds
  have hp2 := pair_G3_bounds
  have hqt := quad_tail_bound _ _ 116351235 110149875 2460 5422 2146 89000 (3693 : ℤ) (89853 : ℤ) (68293 : ℤ) (80821 : ℤ)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    hp1.1 hp2.1 hp1.2.1 hp2.2.1 hp1.2.2.1 hp2.2.2.1 hp1.2.2.2 hp2.2.2.2
    (by omega) (by omega) (by omega) halg
    (by rw [← hconv]; intro m hm1 hm2; exact hr.2.1 m (by omega) hm1)
    (by rw [← hconv]; intro m hm; have := hr.2.2.1 m (by omega); norm_num at this; ring_nf at this ⊢; linarith)
    (by rw [← hconv]; intro m h1 h2; have := hr.2.2.2 m (by omega) h1; norm_num at this; ring_nf at this ⊢; linarith)
  rw [← hconv] at hqt
  refine ⟨hqt.1, hS, ?_, ?_⟩
  · intro m; have := hqt.2.1 m; push_cast at this; linarith
  · intro m hm; have := hqt.2.2 m hm; push_cast at this; linarith
