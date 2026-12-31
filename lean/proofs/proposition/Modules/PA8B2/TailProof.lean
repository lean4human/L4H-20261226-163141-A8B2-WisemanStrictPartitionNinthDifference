import PA8B2.Checker
import PA8B2.TripleConv
import PA8B2.Ladder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Reusable algebraic helper: if 0 ≤ c and x ≤ y, then c * x ≤ c * y, etc.
-- Upper bound helper for pair: 4 * ∑_{k=0}^m (k + C1) * (m - k + C2) ≤ (m + C1 + C2 + 1)^3
theorem sum_lin_mul_lin_le (m : ℕ) (C1 C2 : ℤ) (h1 : 0 ≤ C1) (h2 : 0 ≤ C2) :
    4 * ∑ k ∈ Finset.range (m + 1), ((k : ℤ) + C1) * (((m - k : ℕ) : ℤ) + C2) ≤
      ((m : ℤ) + C1 + C2 + 1) ^ 3 := by
  have hterm : ∀ k ∈ Finset.range (m + 1),
      4 * (((k : ℤ) + C1) * (((m - k : ℕ) : ℤ) + C2)) ≤ ((m : ℤ) + C1 + C2) ^ 2 := by
    intro k hk
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hsub : ((m - k : ℕ) : ℤ) = (m : ℤ) - (k : ℤ) := by omega
    rw [hsub]
    have hsq : 0 ≤ (((k : ℤ) + C1) - (((m : ℤ) - (k : ℤ)) + C2)) ^ 2 := sq_nonneg _
    nlinarith
  have hsum : 4 * ∑ k ∈ Finset.range (m + 1), ((k : ℤ) + C1) * (((m - k : ℕ) : ℤ) + C2) ≤
      ((m : ℤ) + 1) * ((m : ℤ) + C1 + C2) ^ 2 := by
    rw [Finset.mul_sum]
    calc ∑ k ∈ Finset.range (m + 1), 4 * (((k : ℤ) + C1) * (((m - k : ℕ) : ℤ) + C2))
        ≤ ∑ _k ∈ Finset.range (m + 1), ((m : ℤ) + C1 + C2) ^ 2 := Finset.sum_le_sum hterm
      _ = ((m : ℤ) + 1) * ((m : ℤ) + C1 + C2) ^ 2 := by simp
  have hstep : ((m : ℤ) + 1) * ((m : ℤ) + C1 + C2) ^ 2 ≤ ((m : ℤ) + C1 + C2 + 1) ^ 3 := by
    have ha : (0 : ℤ) ≤ (m : ℤ) + C1 + C2 := by omega
    have hb : (0 : ℤ) ≤ C1 + C2 := by omega
    have h1' : (m : ℤ) + 1 ≤ (m : ℤ) + C1 + C2 + 1 := by linarith
    have h2' : ((m : ℤ) + C1 + C2) ^ 2 ≤ ((m : ℤ) + C1 + C2 + 1) ^ 2 := by nlinarith
    nlinarith
  linarith

-- Upper bound helper for quad: 64 * ∑_{k=0}^m (k + C1)^3 * (m - k + C2)^3 ≤ (m + C1 + C2 + 1)^7
theorem sum_cub_mul_cub_le (m : ℕ) (C1 C2 : ℤ) (h1 : 0 ≤ C1) (h2 : 0 ≤ C2) :
    64 * ∑ k ∈ Finset.range (m + 1), ((k : ℤ) + C1) ^ 3 * (((m - k : ℕ) : ℤ) + C2) ^ 3 ≤
      ((m : ℤ) + C1 + C2 + 1) ^ 7 := by
  have hterm : ∀ k ∈ Finset.range (m + 1),
      64 * (((k : ℤ) + C1) ^ 3 * (((m - k : ℕ) : ℤ) + C2) ^ 3) ≤ ((m : ℤ) + C1 + C2) ^ 6 := by
    intro k hk
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hsub : ((m - k : ℕ) : ℤ) = (m : ℤ) - (k : ℤ) := by omega
    rw [hsub]
    have hnn : 0 ≤ 4 * (((k : ℤ) + C1) * (((m : ℤ) - (k : ℤ)) + C2)) := by
      have : 0 ≤ (k : ℤ) + C1 := by omega
      have : 0 ≤ (m : ℤ) - (k : ℤ) + C2 := by omega
      positivity
    have hle : 4 * (((k : ℤ) + C1) * (((m : ℤ) - (k : ℤ)) + C2)) ≤ ((m : ℤ) + C1 + C2) ^ 2 := by
      have hsq : 0 ≤ (((k : ℤ) + C1) - (((m : ℤ) - (k : ℤ)) + C2)) ^ 2 := sq_nonneg _
      nlinarith
    have hpow := pow_le_pow_left₀ hnn hle 3
    calc 64 * (((k : ℤ) + C1) ^ 3 * (((m : ℤ) - (k : ℤ)) + C2) ^ 3)
        = (4 * (((k : ℤ) + C1) * (((m : ℤ) - (k : ℤ)) + C2))) ^ 3 := by ring
      _ ≤ (((m : ℤ) + C1 + C2) ^ 2) ^ 3 := hpow
      _ = ((m : ℤ) + C1 + C2) ^ 6 := by ring
  have hsum : 64 * ∑ k ∈ Finset.range (m + 1), ((k : ℤ) + C1) ^ 3 * (((m - k : ℕ) : ℤ) + C2) ^ 3 ≤
      ((m : ℤ) + 1) * ((m : ℤ) + C1 + C2) ^ 6 := by
    rw [Finset.mul_sum]
    calc ∑ k ∈ Finset.range (m + 1), 64 * (((k : ℤ) + C1) ^ 3 * (((m - k : ℕ) : ℤ) + C2) ^ 3)
        ≤ ∑ _k ∈ Finset.range (m + 1), ((m : ℤ) + C1 + C2) ^ 6 := Finset.sum_le_sum hterm
      _ = ((m : ℤ) + 1) * ((m : ℤ) + C1 + C2) ^ 6 := by simp
  have hstep : ((m : ℤ) + 1) * ((m : ℤ) + C1 + C2) ^ 6 ≤ ((m : ℤ) + C1 + C2 + 1) ^ 7 := by
    have h1' : (m : ℤ) + 1 ≤ (m : ℤ) + C1 + C2 + 1 := by linarith
    have hnn : 0 ≤ (m : ℤ) + C1 + C2 := by omega
    have h2' : ((m : ℤ) + C1 + C2) ^ 6 ≤ ((m : ℤ) + C1 + C2 + 1) ^ 6 :=
      pow_le_pow_left₀ hnn (by linarith) 6
    have h6nn : 0 ≤ ((m : ℤ) + C1 + C2) ^ 6 := by positivity
    calc ((m : ℤ) + 1) * ((m : ℤ) + C1 + C2) ^ 6
        ≤ ((m : ℤ) + C1 + C2 + 1) * ((m : ℤ) + C1 + C2) ^ 6 := mul_le_mul_of_nonneg_right h1' h6nn
      _ ≤ ((m : ℤ) + C1 + C2 + 1) * ((m : ℤ) + C1 + C2 + 1) ^ 6 :=
          mul_le_mul_of_nonneg_left h2' (by omega)
      _ = ((m : ℤ) + C1 + C2 + 1) ^ 7 := by ring
  linarith

-- Level 1 -> Level 2: pair g = conv f1 f2
-- Given exact triple bounds on f1, f2 and finite check of g on [0, Mg],
-- deduce global nonnegativity for n > Ng, global cubic upper bound, and global cubic lower bound!
theorem pair_tail_bound (f1 f2 : ℕ → ℤ)
    (P1 P2 N1 N2 A B Ng Mg : ℕ) (S1 S2 L1 L2 U1 U2 : ℤ)
    (hP1 : 0 < P1) (hP2 : 0 < P2) (hU1 : 0 ≤ U1) (hU2 : 0 ≤ U2) (hS1 : 0 ≤ S1) (hS2 : 0 ≤ S2)
    (hf1_pos : ∀ n, N1 < n → 0 ≤ f1 n)
    (hf2_pos : ∀ n, N2 < n → 0 ≤ f2 n)
    (hf1_S : ∑ k ∈ Finset.range (N1 + 1), max 0 (-f1 k) ≤ S1)
    (hf2_S : ∑ k ∈ Finset.range (N2 + 1), max 0 (-f2 k) ≤ S2)
    (hf1_lo : ∀ n, ((n / P1 : ℕ) : ℤ) - L1 ≤ f1 n)
    (hf2_lo : ∀ n, ((n / P2 : ℕ) : ℤ) - L2 ≤ f2 n)
    (hf1_hi : ∀ n, f1 n ≤ ((n / P1 : ℕ) : ℤ) + U1)
    (hf2_hi : ∀ n, f2 n ≤ ((n / P2 : ℕ) : ℤ) + U2)
    (hA1 : N1 < A) (hA2 : (L1 + 1) * (P1 : ℤ) ≤ (A : ℤ))
    (hB1 : N2 < B) (hB2 : (L2 + 1) * (P2 : ℤ) ≤ (B : ℤ))
    (hMg_ge : A + B + 1 ≤ Mg) (hNg_le : 6000 ≤ Mg) (hN12_le : N1 + N2 ≤ Mg)
    -- Algebraic inequality holding for all m ≥ Mg (checked cleanly via monotonic polynomial!)
    (halg : ∀ m : ℕ, Mg ≤ m →
      6 * ((m : ℤ) - 6000) ^ 3 +
        288 * (S1 * (P1 : ℤ) * ((m : ℤ) + (P2 : ℤ) * U2) + S2 * (P2 : ℤ) * ((m : ℤ) + (P1 : ℤ) * U1)) ≤
      48 * (((m - A - B : ℕ) : ℤ) * (((m - A - B : ℕ) : ℤ) - 1) * (((m - A - B : ℕ) : ℤ) + 1)))
    -- Finite checks on [0, Mg]:
    (hfin_nn : ∀ m, Ng < m → m ≤ Mg → 0 ≤ conv f1 f2 m)
    (hfin_ub : ∀ m, m ≤ Mg → 4 * ((P1 * P2 : ℕ) : ℤ) * conv f1 f2 m ≤ ((m : ℤ) + (P1 : ℤ) * U1 + (P2 : ℤ) * U2 + 1) ^ 3)
    (hfin_lb : ∀ m, 6000 ≤ m → m ≤ Mg → ((m : ℤ) - 6000) ^ 3 ≤ 48 * ((P1 * P2 : ℕ) : ℤ) * conv f1 f2 m) :
    (∀ m, Ng < m → 0 ≤ conv f1 f2 m) ∧
    (∀ m, 4 * ((P1 * P2 : ℕ) : ℤ) * conv f1 f2 m ≤ ((m : ℤ) + (P1 : ℤ) * U1 + (P2 : ℤ) * U2 + 1) ^ 3) ∧
    (∀ m : ℕ, 6000 ≤ m → ((m : ℤ) - 6000) ^ 3 ≤ 48 * ((P1 * P2 : ℕ) : ℤ) * conv f1 f2 m) := by
  have hP1z : (0 : ℤ) < (P1 : ℤ) := by exact_mod_cast hP1
  have hP2z : (0 : ℤ) < (P2 : ℤ) := by exact_mod_cast hP2
  -- First prove scaled lower bound for m ≥ Mg:
  have hlb_tail : ∀ m, Mg ≤ m → ((m : ℤ) - 6000) ^ 3 ≤ 48 * ((P1 * P2 : ℕ) : ℤ) * conv f1 f2 m := by
    intro m hm
    -- Apply conv_lower_bound to F = P1 * f1, G = P2 * f2!
    let F : ℕ → ℤ := fun n => (P1 : ℤ) * f1 n
    let G : ℕ → ℤ := fun n => (P2 : ℤ) * f2 n
    have hconv_scale : conv F G m = ((P1 * P2 : ℕ) : ℤ) * conv f1 f2 m := by
      unfold conv
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      dsimp only [F, G]; push_cast; ring
    have hF_pos : ∀ n, N1 < n → 0 ≤ F n := fun n hn => mul_nonneg (le_of_lt hP1z) (hf1_pos n hn)
    have hG_pos : ∀ n, N2 < n → 0 ≤ G n := fun n hn => mul_nonneg (le_of_lt hP2z) (hf2_pos n hn)
    have hSF : ∑ k ∈ Finset.range (N1 + 1), max 0 (-F k) ≤ (P1 : ℤ) * S1 := by
      have heq : ∀ k, max 0 (-F k) = (P1 : ℤ) * max 0 (-f1 k) := by
        intro k; dsimp only [F]; rw [← mul_neg, mul_max_of_nonneg _ _ (le_of_lt hP1z), mul_zero]
      simp_rw [heq, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hf1_S (le_of_lt hP1z)
    have hSG : ∑ k ∈ Finset.range (N2 + 1), max 0 (-G k) ≤ (P2 : ℤ) * S2 := by
      have heq : ∀ k, max 0 (-G k) = (P2 : ℤ) * max 0 (-f2 k) := by
        intro k; dsimp only [G]; rw [← mul_neg, mul_max_of_nonneg _ _ (le_of_lt hP2z), mul_zero]
      simp_rw [heq, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hf2_S (le_of_lt hP2z)
    have hUF : ∀ n, F n ≤ (n : ℤ) + (P1 : ℤ) * U1 := by
      intro n
      have hdiv : (P1 : ℤ) * ((n / P1 : ℕ) : ℤ) ≤ (n : ℤ) := by
        have := Nat.mul_div_le n P1; exact_mod_cast this
      have := mul_le_mul_of_nonneg_left (hf1_hi n) (le_of_lt hP1z)
      dsimp only [F]; linarith
    have hUG : ∀ n, G n ≤ (n : ℤ) + (P2 : ℤ) * U2 := by
      intro n
      have hdiv : (P2 : ℤ) * ((n / P2 : ℕ) : ℤ) ≤ (n : ℤ) := by
        have := Nat.mul_div_le n P2; exact_mod_cast this
      have := mul_le_mul_of_nonneg_left (hf2_hi n) (le_of_lt hP2z)
      dsimp only [G]; linarith
    have hLF : ∀ n, A ≤ n → ((n - A : ℕ) : ℤ) ≤ F n := by
      intro n hn
      have hdiv : (n : ℤ) - (P1 : ℤ) ≤ (P1 : ℤ) * ((n / P1 : ℕ) : ℤ) := by
        have hdm := Nat.div_add_mod n P1
        have hlt := Nat.mod_lt n hP1
        have hdmz : (P1 : ℤ) * ((n / P1 : ℕ) : ℤ) + ((n % P1 : ℕ) : ℤ) = (n : ℤ) := by exact_mod_cast hdm
        have hltz : ((n % P1 : ℕ) : ℤ) < (P1 : ℤ) := by exact_mod_cast hlt
        linarith
      have hmul := mul_le_mul_of_nonneg_left (hf1_lo n) (le_of_lt hP1z)
      have hsub : ((n - A : ℕ) : ℤ) = (n : ℤ) - (A : ℤ) := by omega
      rw [hsub]; dsimp only [F]; linarith
    have hLG : ∀ n, B ≤ n → ((n - B : ℕ) : ℤ) ≤ G n := by
      intro n hn
      have hdiv : (n : ℤ) - (P2 : ℤ) ≤ (P2 : ℤ) * ((n / P2 : ℕ) : ℤ) := by
        have hdm := Nat.div_add_mod n P2
        have hlt := Nat.mod_lt n hP2
        have hdmz : (P2 : ℤ) * ((n / P2 : ℕ) : ℤ) + ((n % P2 : ℕ) : ℤ) = (n : ℤ) := by exact_mod_cast hdm
        have hltz : ((n % P2 : ℕ) : ℤ) < (P2 : ℤ) := by exact_mod_cast hlt
        linarith
      have hmul := mul_le_mul_of_nonneg_left (hf2_lo n) (le_of_lt hP2z)
      have hsub : ((n - B : ℕ) : ℤ) = (n : ℤ) - (B : ℤ) := by omega
      rw [hsub]; dsimp only [G]; linarith
    have hcb := conv_lower_bound F G
      (fun n => (n : ℤ) + (P1 : ℤ) * U1) (fun n => (n : ℤ) + (P2 : ℤ) * U2)
      (fun r => (r : ℤ)) (fun r => (r : ℤ))
      N1 N2 A B ((P1 : ℤ) * S1) ((P2 : ℤ) * S2)
      hF_pos hG_pos hSF hSG
      hUF (fun a b hab => by omega) (fun n => by nlinarith)
      hUG (fun a b hab => by omega) (fun n => by nlinarith)
      hLF (fun r => by omega) hLG (fun r => by omega)
      hA1 hB1 m (by omega)
    rw [hconv_scale] at hcb
    have hsum := sum_r_mul_sub_eq (m - A - B)
    have halg_m := halg m hm
    nlinarith
  refine ⟨?_, ?_, ?_⟩
  · intro m hm
    by_cases hle : m ≤ Mg
    · exact hfin_nn m hm hle
    · have hge : Mg ≤ m := by omega
      have hlb := hlb_tail m hge
      have hm6 : (6000 : ℤ) ≤ (m : ℤ) := by omega
      have hcub : (0 : ℤ) ≤ ((m : ℤ) - 6000) ^ 3 := by positivity
      have hQpos : (0 : ℤ) < 48 * ((P1 * P2 : ℕ) : ℤ) := by positivity
      nlinarith
  · intro m
    by_cases hle : m ≤ Mg
    · exact hfin_ub m hle
    · have hmgt : N1 + N2 < m := by omega
      let F : ℕ → ℤ := fun n => (P1 : ℤ) * f1 n
      let G : ℕ → ℤ := fun n => (P2 : ℤ) * f2 n
      have hconv_scale : conv F G m = ((P1 * P2 : ℕ) : ℤ) * conv f1 f2 m := by
        unfold conv; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        dsimp only [F, G]; push_cast; ring
      have hUF : ∀ n, F n ≤ (n : ℤ) + (P1 : ℤ) * U1 := by
        intro n
        have hdiv : (P1 : ℤ) * ((n / P1 : ℕ) : ℤ) ≤ (n : ℤ) := by
          have := Nat.mul_div_le n P1; exact_mod_cast this
        have := mul_le_mul_of_nonneg_left (hf1_hi n) (le_of_lt hP1z)
        dsimp only [F]; linarith
      have hUG : ∀ n, G n ≤ (n : ℤ) + (P2 : ℤ) * U2 := by
        intro n
        have hdiv : (P2 : ℤ) * ((n / P2 : ℕ) : ℤ) ≤ (n : ℤ) := by
          have := Nat.mul_div_le n P2; exact_mod_cast this
        have := mul_le_mul_of_nonneg_left (hf2_hi n) (le_of_lt hP2z)
        dsimp only [G]; linarith
      have hub := conv_upper_bound F G
        (fun n => (n : ℤ) + (P1 : ℤ) * U1) (fun n => (n : ℤ) + (P2 : ℤ) * U2)
        N1 N2
        (fun n hn => mul_nonneg (le_of_lt hP1z) (hf1_pos n hn))
        (fun n hn => mul_nonneg (le_of_lt hP2z) (hf2_pos n hn))
        hUF (fun n => by nlinarith) hUG (fun n => by nlinarith) m hmgt
      rw [hconv_scale] at hub
      have hlin := sum_lin_mul_lin_le m ((P1 : ℤ) * U1) ((P2 : ℤ) * U2) (by positivity) (by positivity)
      linarith
  · intro m hm
    by_cases hle : m ≤ Mg
    · exact hfin_lb m hm hle
    · exact hlb_tail m (by omega)

-- Level 2 -> Level 3: quad h = conv g1 g2
theorem quad_tail_bound (g1 g2 : ℕ → ℤ)
    (Q1 Q2 N1 N2 Nh Mh : ℕ) (S1 S2 C1 C2 : ℤ)
    (hQ1 : 0 < Q1) (hQ2 : 0 < Q2) (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) (hS1 : 0 ≤ S1) (hS2 : 0 ≤ S2)
    (hg1_pos : ∀ n, N1 < n → 0 ≤ g1 n)
    (hg2_pos : ∀ n, N2 < n → 0 ≤ g2 n)
    (hg1_S : ∑ k ∈ Finset.range (N1 + 1), max 0 (-g1 k) ≤ S1)
    (hg2_S : ∑ k ∈ Finset.range (N2 + 1), max 0 (-g2 k) ≤ S2)
    (hg1_ub : ∀ n, 4 * (Q1 : ℤ) * g1 n ≤ ((n : ℤ) + C1) ^ 3)
    (hg2_ub : ∀ n, 4 * (Q2 : ℤ) * g2 n ≤ ((n : ℤ) + C2) ^ 3)
    (hg1_lb : ∀ n : ℕ, 6000 ≤ n → ((n : ℤ) - 6000) ^ 3 ≤ 48 * (Q1 : ℤ) * g1 n)
    (hg2_lb : ∀ n : ℕ, 6000 ≤ n → ((n : ℤ) - 6000) ^ 3 ≤ 48 * (Q2 : ℤ) * g2 n)
    (hN1 : N1 < 6000) (hN2 : N2 < 6000) (hMh_ge : 12050 ≤ Mh)
    (halg : ∀ m : ℕ, Mh ≤ m →
      4 * 320 * 48 * 48 * ((m : ℤ) - 3000) ^ 7 +
        320 * 48 * 48 * 3000000 * (S1 * (Q1 : ℤ) * ((m : ℤ) + C2) ^ 3 + S2 * (Q2 : ℤ) * ((m : ℤ) + C1) ^ 3) ≤
      4 * 3000000 * ((m - 12000 : ℕ) : ℤ) ^ 7)
    (hfin_nn : ∀ m, Nh < m → m ≤ Mh → 0 ≤ conv g1 g2 m)
    (hfin_ub : ∀ m, m ≤ Mh → 1024 * ((Q1 * Q2 : ℕ) : ℤ) * conv g1 g2 m ≤ ((m : ℤ) + C1 + C2 + 1) ^ 7)
    (hfin_lb : ∀ m, 3000 ≤ m → m ≤ Mh → ((m : ℤ) - 3000) ^ 7 ≤ 3000000 * ((Q1 * Q2 : ℕ) : ℤ) * conv g1 g2 m) :
    (∀ m, Nh < m → 0 ≤ conv g1 g2 m) ∧
    (∀ m, 1024 * ((Q1 * Q2 : ℕ) : ℤ) * conv g1 g2 m ≤ ((m : ℤ) + C1 + C2 + 1) ^ 7) ∧
    (∀ m : ℕ, 3000 ≤ m → ((m : ℤ) - 3000) ^ 7 ≤ 3000000 * ((Q1 * Q2 : ℕ) : ℤ) * conv g1 g2 m) := by
  have hQ1z : (0 : ℤ) < (Q1 : ℤ) := by exact_mod_cast hQ1
  have hQ2z : (0 : ℤ) < (Q2 : ℤ) := by exact_mod_cast hQ2
  have hlb_tail : ∀ m, Mh ≤ m → ((m : ℤ) - 3000) ^ 7 ≤ 3000000 * ((Q1 * Q2 : ℕ) : ℤ) * conv g1 g2 m := by
    intro m hm
    let F : ℕ → ℤ := fun n => 48 * (Q1 : ℤ) * g1 n
    let G : ℕ → ℤ := fun n => 48 * (Q2 : ℤ) * g2 n
    have hconv_scale : conv F G m = 48 * 48 * ((Q1 * Q2 : ℕ) : ℤ) * conv g1 g2 m := by
      unfold conv; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      dsimp only [F, G]; push_cast; ring
    have hSF : ∑ k ∈ Finset.range (N1 + 1), max 0 (-F k) ≤ 48 * (Q1 : ℤ) * S1 := by
      have heq : ∀ k, max 0 (-F k) = (48 * (Q1 : ℤ)) * max 0 (-g1 k) := by
        intro k; dsimp only [F]; rw [← mul_neg, mul_max_of_nonneg _ _ (by positivity), mul_zero]
      simp_rw [heq, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hg1_S (by positivity)
    have hSG : ∑ k ∈ Finset.range (N2 + 1), max 0 (-G k) ≤ 48 * (Q2 : ℤ) * S2 := by
      have heq : ∀ k, max 0 (-G k) = (48 * (Q2 : ℤ)) * max 0 (-g2 k) := by
        intro k; dsimp only [G]; rw [← mul_neg, mul_max_of_nonneg _ _ (by positivity), mul_zero]
      simp_rw [heq, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hg2_S (by positivity)
    have hUF : ∀ n, F n ≤ 12 * ((n : ℤ) + C1) ^ 3 := by
      intro n; dsimp only [F]; linarith [hg1_ub n]
    have hUG : ∀ n, G n ≤ 12 * ((n : ℤ) + C2) ^ 3 := by
      intro n; dsimp only [G]; linarith [hg2_ub n]
    have hLF : ∀ n, 6000 ≤ n → ((n - 6000 : ℕ) : ℤ) ^ 3 ≤ F n := by
      intro n hn; have hsub : ((n - 6000 : ℕ) : ℤ) = (n : ℤ) - 6000 := by omega
      rw [hsub]; exact hg1_lb n hn
    have hLG : ∀ n, 6000 ≤ n → ((n - 6000 : ℕ) : ℤ) ^ 3 ≤ G n := by
      intro n hn; have hsub : ((n - 6000 : ℕ) : ℤ) = (n : ℤ) - 6000 := by omega
      rw [hsub]; exact hg2_lb n hn
    have hcb := conv_lower_bound F G
      (fun n => 12 * ((n : ℤ) + C1) ^ 3) (fun n => 12 * ((n : ℤ) + C2) ^ 3)
      (fun r => (r : ℤ) ^ 3) (fun r => (r : ℤ) ^ 3)
      N1 N2 6000 6000 (48 * (Q1 : ℤ) * S1) (48 * (Q2 : ℤ) * S2)
      (fun n hn => mul_nonneg (by positivity) (hg1_pos n hn))
      (fun n hn => mul_nonneg (by positivity) (hg2_pos n hn))
      hSF hSG
      hUF (fun a b hab => by
        have : (0 : ℤ) ≤ (a : ℤ) + C1 := by omega
        have := pow_le_pow_left₀ this (show (a : ℤ) + C1 ≤ (b : ℤ) + C1 by omega) 3
        linarith) (fun n => by positivity)
      hUG (fun a b hab => by
        have : (0 : ℤ) ≤ (a : ℤ) + C2 := by omega
        have := pow_le_pow_left₀ this (show (a : ℤ) + C2 ≤ (b : ℤ) + C2 by omega) 3
        linarith) (fun n => by positivity)
      hLF (fun r => by positivity) hLG (fun r => by positivity)
      hN1 hN2 m (by omega)
    rw [hconv_scale] at hcb
    have hsub12 : m - 6000 - 6000 = m - 12000 := by omega
    rw [hsub12] at hcb
    have hsum := sum_r3_mul_sub3_ge (m - 12000) (by omega)
    have halg_m := halg m hm
    -- Multiply hcb by 4 * 320 * 3000000:
    -- 4 * 320 * 3000000 * 48 * 48 * Q1*Q2 * conv ≥ 4 * 3000000 * D^7 - 4 * 320 * 3000000 * (48*Q1*S1*12*(m+C2)^3 + ...)
    -- Wait: 4 * 48 * 12 = 48 * 48!! Exact match with halg!
    have hmul := mul_le_mul_of_nonneg_left hcb (show (0 : ℤ) ≤ 4 * 320 * 3000000 by positivity)
    have hmul_sum := mul_le_mul_of_nonneg_left hsum (show (0 : ℤ) ≤ 4 * 3000000 by positivity)
    have hpos_fac : (0 : ℤ) < 4 * 320 * 48 * 48 := by positivity
    nlinarith
  refine ⟨?_, ?_, ?_⟩
  · intro m hm
    by_cases hle : m ≤ Mh
    · exact hfin_nn m hm hle
    · have hlb := hlb_tail m (by omega)
      have hm3 : (3000 : ℤ) ≤ (m : ℤ) := by omega
      have hpow : (0 : ℤ) ≤ ((m : ℤ) - 3000) ^ 7 := by positivity
      have hRpos : (0 : ℤ) < 3000000 * ((Q1 * Q2 : ℕ) : ℤ) := by positivity
      nlinarith
  · intro m
    by_cases hle : m ≤ Mh
    · exact hfin_ub m hle
    · have hmgt : N1 + N2 < m := by omega
      let F : ℕ → ℤ := fun n => 4 * (Q1 : ℤ) * g1 n
      let G : ℕ → ℤ := fun n => 4 * (Q2 : ℤ) * g2 n
      have hconv_scale : conv F G m = 16 * ((Q1 * Q2 : ℕ) : ℤ) * conv g1 g2 m := by
        unfold conv; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        dsimp only [F, G]; push_cast; ring
      have hub := conv_upper_bound F G
        (fun n => ((n : ℤ) + C1) ^ 3) (fun n => ((n : ℤ) + C2) ^ 3)
        N1 N2
        (fun n hn => mul_nonneg (by positivity) (hg1_pos n hn))
        (fun n hn => mul_nonneg (by positivity) (hg2_pos n hn))
        hg1_ub (fun n => by positivity) hg2_ub (fun n => by positivity) m hmgt
      rw [hconv_scale] at hub
      have hcub := sum_cub_mul_cub_le m C1 C2 hC1 hC2
      linarith
  · intro m hm
    by_cases hle : m ≤ Mh
    · exact hfin_lb m hm hle
    · exact hlb_tail m (by omega)

-- Level 3 -> Level 4: cSeq 25 = conv h0 h1
theorem c25_tail_bound (h0 h1 : ℕ → ℤ)
    (R0 R1 N0 N1 Mc : ℕ) (S0 S1 C0 C1 Bval : ℤ)
    (hR0 : 0 < R0) (hR1 : 0 < R1) (hC0 : 0 ≤ C0) (hC1 : 0 ≤ C1) (hS0 : 0 ≤ S0) (hS1 : 0 ≤ S1)
    (h0_pos : ∀ n, N0 < n → 0 ≤ h0 n)
    (h1_pos : ∀ n, N1 < n → 0 ≤ h1 n)
    (h0_S : ∑ k ∈ Finset.range (N0 + 1), max 0 (-h0 k) ≤ S0)
    (h1_S : ∑ k ∈ Finset.range (N1 + 1), max 0 (-h1 k) ≤ S1)
    (h0_ub : ∀ n, 1024 * (R0 : ℤ) * h0 n ≤ ((n : ℤ) + C0) ^ 7)
    (h1_ub : ∀ n, 1024 * (R1 : ℤ) * h1 n ≤ ((n : ℤ) + C1) ^ 7)
    (h0_lb : ∀ n : ℕ, 3000 ≤ n → ((n : ℤ) - 3000) ^ 7 ≤ 3000000 * (R0 : ℤ) * h0 n)
    (h1_lb : ∀ n : ℕ, 3000 ≤ n → ((n : ℤ) - 3000) ^ 7 ≤ 3000000 * (R1 : ℤ) * h1 n)
    (hN0 : N0 < 3000) (hN1 : N1 < 3000) (hMc_ge : 6100 ≤ Mc)
    (halg : ∀ m : ℕ, Mc ≤ m →
      120000 * (3000000 : ℤ) ^ 2 * (S0 * (R0 : ℤ) * ((m : ℤ) + C1) ^ 7 + S1 * (R1 : ℤ) * ((m : ℤ) + C0) ^ 7) +
        1024 * 120000 * (3000000 : ℤ) ^ 2 * (R0 : ℤ) * (R1 : ℤ) * Bval <
      1024 * ((m - 6000 : ℕ) : ℤ) ^ 15) :
    ∀ m, Mc ≤ m → Bval < conv h0 h1 m := by
  intro m hm
  have hR0z : (0 : ℤ) < (R0 : ℤ) := by exact_mod_cast hR0
  have hR1z : (0 : ℤ) < (R1 : ℤ) := by exact_mod_cast hR1
  let F : ℕ → ℤ := fun n => 3000000 * (R0 : ℤ) * h0 n
  let G : ℕ → ℤ := fun n => 3000000 * (R1 : ℤ) * h1 n
  have hconv_scale : conv F G m = (3000000 : ℤ) ^ 2 * (R0 : ℤ) * (R1 : ℤ) * conv h0 h1 m := by
    unfold conv; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    dsimp only [F, G]; ring
  -- Scale by 1024 on F, G to avoid fractions in upper bound:
  -- Actually: 1024 * F n = 3000000 * (1024 * R0 * h0 n) ≤ 3000000 * (n + C0)^7!
  let F' : ℕ → ℤ := fun n => 1024 * F n
  let G' : ℕ → ℤ := fun n => 1024 * G n
  have hconv_scale' : conv F' G' m = 1024 * 1024 * (3000000 : ℤ) ^ 2 * (R0 : ℤ) * (R1 : ℤ) * conv h0 h1 m := by
    unfold conv; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    dsimp only [F', G', F, G]; ring
  have hSF : ∑ k ∈ Finset.range (N0 + 1), max 0 (-F' k) ≤ 1024 * 3000000 * (R0 : ℤ) * S0 := by
    have heq : ∀ k, max 0 (-F' k) = (1024 * 3000000 * (R0 : ℤ)) * max 0 (-h0 k) := by
      intro k; dsimp only [F', F]
      have : -(1024 * (3000000 * (R0 : ℤ) * h0 k)) = (1024 * 3000000 * (R0 : ℤ)) * (-h0 k) := by ring
      rw [this, mul_max_of_nonneg _ _ (by positivity), mul_zero]
    simp_rw [heq, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left h0_S (by positivity)
  have hSG : ∑ k ∈ Finset.range (N1 + 1), max 0 (-G' k) ≤ 1024 * 3000000 * (R1 : ℤ) * S1 := by
    have heq : ∀ k, max 0 (-G' k) = (1024 * 3000000 * (R1 : ℤ)) * max 0 (-h1 k) := by
      intro k; dsimp only [G', G]
      have : -(1024 * (3000000 * (R1 : ℤ) * h1 k)) = (1024 * 3000000 * (R1 : ℤ)) * (-h1 k) := by ring
      rw [this, mul_max_of_nonneg _ _ (by positivity), mul_zero]
    simp_rw [heq, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left h1_S (by positivity)
  have hUF : ∀ n, F' n ≤ 3000000 * ((n : ℤ) + C0) ^ 7 := by
    intro n; dsimp only [F', F]
    have := mul_le_mul_of_nonneg_left (h0_ub n) (show (0 : ℤ) ≤ 3000000 by positivity)
    linarith
  have hUG : ∀ n, G' n ≤ 3000000 * ((n : ℤ) + C1) ^ 7 := by
    intro n; dsimp only [G', G]
    have := mul_le_mul_of_nonneg_left (h1_ub n) (show (0 : ℤ) ≤ 3000000 by positivity)
    linarith
  have hLF : ∀ n, 3000 ≤ n → 1024 * ((n - 3000 : ℕ) : ℤ) ^ 7 ≤ F' n := by
    intro n hn; have hsub : ((n - 3000 : ℕ) : ℤ) = (n : ℤ) - 3000 := by omega
    rw [hsub]; dsimp only [F', F]; linarith [h0_lb n hn]
  have hLG : ∀ n, 3000 ≤ n → 1024 * ((n - 3000 : ℕ) : ℤ) ^ 7 ≤ G' n := by
    intro n hn; have hsub : ((n - 3000 : ℕ) : ℤ) = (n : ℤ) - 3000 := by omega
    rw [hsub]; dsimp only [G', G]; linarith [h1_lb n hn]
  have hcb := conv_lower_bound F' G'
    (fun n => 3000000 * ((n : ℤ) + C0) ^ 7) (fun n => 3000000 * ((n : ℤ) + C1) ^ 7)
    (fun r => 1024 * (r : ℤ) ^ 7) (fun r => 1024 * (r : ℤ) ^ 7)
    N0 N1 3000 3000 (1024 * 3000000 * (R0 : ℤ) * S0) (1024 * 3000000 * (R1 : ℤ) * S1)
    (fun n hn => mul_nonneg (by positivity) (mul_nonneg (by positivity) (h0_pos n hn)))
    (fun n hn => mul_nonneg (by positivity) (mul_nonneg (by positivity) (h1_pos n hn)))
    hSF hSG
    hUF (fun a b hab => by
      have : (0 : ℤ) ≤ (a : ℤ) + C0 := by omega
      have := pow_le_pow_left₀ this (show (a : ℤ) + C0 ≤ (b : ℤ) + C0 by omega) 7
      linarith) (fun n => by positivity)
    hUG (fun a b hab => by
      have : (0 : ℤ) ≤ (a : ℤ) + C1 := by omega
      have := pow_le_pow_left₀ this (show (a : ℤ) + C1 ≤ (b : ℤ) + C1 by omega) 7
      linarith) (fun n => by positivity)
    hLF (fun r => by positivity) hLG (fun r => by positivity)
    hN0 hN1 m (by omega)
  rw [hconv_scale'] at hcb
  have hsub6 : m - 3000 - 3000 = m - 6000 := by omega
  rw [hsub6] at hcb
  have hpull : ∑ r ∈ Finset.range (m - 6000 + 1),
      (1024 * (r : ℤ) ^ 7) * (1024 * ((m - 6000 - r : ℕ) : ℤ) ^ 7) =
      1024 * 1024 * ∑ r ∈ Finset.range (m - 6000 + 1), ((r : ℤ) ^ 7 * ((m - 6000 - r : ℕ) : ℤ) ^ 7) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun r _ => by ring)
  rw [hpull] at hcb
  have hsum := sum_r7_mul_sub7_ge (m - 6000) (by omega)
  have halg_m := halg m hm
  have hmul := mul_le_mul_of_nonneg_left hcb (show (0 : ℤ) ≤ 120000 by positivity)
  have hmul_sum := mul_le_mul_of_nonneg_left hsum (show (0 : ℤ) ≤ 1024 * 1024 by positivity)
  have hpos_fac : (0 : ℤ) < 1024 * 1024 * 120000 * (3000000 : ℤ) ^ 2 * (R0 : ℤ) * (R1 : ℤ) := by positivity
  nlinarith
