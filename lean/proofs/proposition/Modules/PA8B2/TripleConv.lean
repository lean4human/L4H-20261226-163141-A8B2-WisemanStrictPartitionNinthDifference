import PA8B2.Checker
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

def conv (f g : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), f k * g (n - k)

theorem divStep_add_mul (d : ℕ) (hd : 0 < d) (a : ℕ → ℤ) (n k : ℕ) :
    divStep d a (n + k * d) = divStep d a n + ∑ j ∈ Finset.range k, a (n + (j + 1) * d) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ← ih]
    have hge : d ≤ n + (k + 1) * d := by nlinarith
    rw [divStep_eq_add d a (n + (k + 1) * d) hd hge]
    have hsub : n + (k + 1) * d - d = n + k * d := by
      have : (k + 1) * d = k * d + d := by ring
      omega
    rw [hsub, add_comm]

theorem divStep_delta0 (a : ℕ) (ha : 0 < a) (n : ℕ) :
    divStep a delta0 n = if a ∣ n then 1 else 0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hle : a ≤ n
    · rw [divStep_eq_add a delta0 n ha hle]
      have hne : n ≠ 0 := by omega
      have hd0 : delta0 n = 0 := by simp [delta0, hne]
      rw [hd0, zero_add, ih (n - a) (by omega)]
      have hdvd : a ∣ (n - a) ↔ a ∣ n := by
        constructor
        · rintro ⟨q, hq⟩; exact ⟨q + 1, by rw [Nat.mul_add, mul_one]; omega⟩
        · rintro ⟨q, hq⟩; exact ⟨q - 1, by
            cases q with
            | zero => simp at hq; omega
            | succ q' => simp only [Nat.add_sub_cancel]; rw [Nat.mul_add, mul_one] at hq; omega⟩
      simp [hdvd]
    · rw [divStep_eq_of_lt a delta0 n (by omega)]
      cases n with
      | zero => simp [delta0]
      | succ m =>
        have hnd : ¬ (a ∣ m + 1) := by
          rintro ⟨q, hq⟩
          cases q with
          | zero => omega
          | succ q' => nlinarith
        simp [delta0, hnd]

theorem mod_bij_range (m b c : ℕ) (hm : 0 < m) (hcop : Nat.Coprime m c) :
    (Finset.range m).image (fun j => (b + (j + 1) * c) % m) = Finset.range m := by
  have hinj : Set.InjOn (fun j => (b + (j + 1) * c) % m) (Finset.range m : Set ℕ) := by
    intro j1 hj1 j2 hj2 heq
    have h1 : j1 < m := Finset.mem_range.mp hj1
    have h2 : j2 < m := Finset.mem_range.mp hj2
    have hmod : (b + (j1 + 1) * c) % m = (b + (j2 + 1) * c) % m := heq
    by_cases hle : j1 ≤ j2
    · have hdvd : m ∣ (j2 - j1) * c := by
        have hdiff : (b + (j2 + 1) * c) - (b + (j1 + 1) * c) = (j2 - j1) * c := by
          have : (j2 - j1) * c + (j1 + 1) * c = (j2 + 1) * c := by
            rw [← add_mul]; congr 1; omega
          omega
        have hdiv : m ∣ (b + (j2 + 1) * c) - (b + (j1 + 1) * c) := by
          rw [Nat.dvd_iff_mod_eq_zero]
          have hle2 : b + (j1 + 1) * c ≤ b + (j2 + 1) * c := by nlinarith
          have hq1 := Nat.div_add_mod (b + (j1 + 1) * c) m
          have hq2 := Nat.div_add_mod (b + (j2 + 1) * c) m
          have : (b + (j2 + 1) * c) - (b + (j1 + 1) * c) = m * ((b + (j2 + 1) * c) / m - (b + (j1 + 1) * c) / m) := by
            have hqle : (b + (j1 + 1) * c) / m ≤ (b + (j2 + 1) * c) / m := Nat.div_le_div_right hle2
            rw [Nat.mul_sub_left_distrib]
            omega
          rw [this, Nat.mul_mod_right]
        rwa [hdiff] at hdiv
      have hdvd2 : m ∣ (j2 - j1) := hcop.dvd_of_dvd_mul_right hdvd
      have hlt : j2 - j1 < m := by omega
      have h0 : j2 - j1 = 0 := Nat.eq_zero_of_dvd_of_lt hdvd2 hlt
      omega
    · have hdvd : m ∣ (j1 - j2) * c := by
        have hdiff : (b + (j1 + 1) * c) - (b + (j2 + 1) * c) = (j1 - j2) * c := by
          have : (j1 - j2) * c + (j2 + 1) * c = (j1 + 1) * c := by
            rw [← add_mul]; congr 1; omega
          omega
        have hdiv : m ∣ (b + (j1 + 1) * c) - (b + (j2 + 1) * c) := by
          rw [Nat.dvd_iff_mod_eq_zero]
          have hle2 : b + (j2 + 1) * c ≤ b + (j1 + 1) * c := by nlinarith
          have hq1 := Nat.div_add_mod (b + (j1 + 1) * c) m
          have hq2 := Nat.div_add_mod (b + (j2 + 1) * c) m
          have : (b + (j1 + 1) * c) - (b + (j2 + 1) * c) = m * ((b + (j1 + 1) * c) / m - (b + (j2 + 1) * c) / m) := by
            have hqle : (b + (j2 + 1) * c) / m ≤ (b + (j1 + 1) * c) / m := Nat.div_le_div_right hle2
            rw [Nat.mul_sub_left_distrib]
            omega
          rw [this, Nat.mul_mod_right]
        rwa [hdiff] at hdiv
      have hdvd2 : m ∣ (j1 - j2) := hcop.dvd_of_dvd_mul_right hdvd
      have hlt : j1 - j2 < m := by omega
      have h0 : j1 - j2 = 0 := Nat.eq_zero_of_dvd_of_lt hdvd2 hlt
      omega
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
    exact Finset.mem_range.mpr (Nat.mod_lt _ hm)
  · rw [Finset.card_image_of_injOn hinj]

theorem sum_mod_bij (m b c : ℕ) (hm : 0 < m) (hcop : Nat.Coprime m c) (F : ℕ → ℤ) :
    ∑ j ∈ Finset.range m, F ((b + (j + 1) * c) % m) = ∑ r ∈ Finset.range m, F r := by
  have hinj : Set.InjOn (fun j => (b + (j + 1) * c) % m) (Finset.range m : Set ℕ) := by
    have hcard : ((Finset.range m).image (fun j => (b + (j + 1) * c) % m)).card = (Finset.range m).card := by
      rw [mod_bij_range m b c hm hcop]
    exact Finset.injOn_of_card_image_eq hcard
  rw [← Finset.sum_image (fun x hx y hy h => hinj hx hy h), mod_bij_range m b c hm hcop]

theorem pair_period (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b) (n : ℕ) :
    divStep b (divStep a delta0) (n + a * b) = divStep b (divStep a delta0) n + 1 := by
  rw [divStep_add_mul b hb (divStep a delta0) n a]
  congr 1
  have h1 : ∑ j ∈ Finset.range a, divStep a delta0 (n + (j + 1) * b) =
      ∑ j ∈ Finset.range a, (if (n + (j + 1) * b) % a = 0 then (1 : ℤ) else 0) := by
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [divStep_delta0 a ha]; simp [Nat.dvd_iff_mod_eq_zero]
  rw [h1, sum_mod_bij a n b ha hab (fun r => if r = 0 then (1 : ℤ) else 0)]
  rw [Finset.sum_ite_eq' (Finset.range a) 0 (fun _ => (1 : ℤ))]
  simp [ha]

theorem periodic_mod (P : ℕ) (hP : 0 < P) (F : ℕ → ℤ) (hper : ∀ m, F (m + P) = F m) (m : ℕ) :
    F m = F (m % P) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hlt : m < P
    · rw [Nat.mod_eq_of_lt hlt]
    · have hge : P ≤ m := by omega
      have heq : m = (m - P) + P := by omega
      conv_lhs => rw [heq]
      rw [hper (m - P), ih (m - P) (by omega)]
      congr 1
      conv_rhs => rw [heq]
      rw [Nat.add_mod_right]

theorem triple_period (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : Nat.Coprime a b) (hac : Nat.Coprime a c) (hbc : Nat.Coprime b c) (n : ℕ) :
    diff1 (divStep c (divStep b (divStep a delta0))) (n + a * b * c) =
      diff1 (divStep c (divStep b (divStep a delta0))) n + 1 := by
  let r := divStep b (divStep a delta0)
  let g := divStep c r
  let P := a * b
  have hP : 0 < P := Nat.mul_pos ha hb
  have hcop : Nat.Coprime P c := Nat.Coprime.mul_left hac hbc
  have hr_per : ∀ m, r (m + P) = r m + 1 := pair_period a b ha hb hab
  let dr : ℕ → ℤ := fun m => r (m + 1) - r m
  have hdr_per : ∀ m, dr (m + P) = dr m := by
    intro m
    dsimp only [dr]
    have h1 : m + P + 1 = (m + 1) + P := by omega
    rw [h1, hr_per (m + 1), hr_per m]
    ring
  have hsum_dr : ∑ j ∈ Finset.range P, dr j = 1 := by
    have htel : ∀ k, ∑ j ∈ Finset.range k, dr j = r k - r 0 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        dsimp only [dr]
        ring
    rw [htel P]
    have h0 : r P = r 0 + 1 := by simpa using hr_per 0
    linarith
  cases n with
  | zero =>
    have hPc_pos : 0 < P * c := Nat.mul_pos hP hc
    have hsub1 : P * c = (P * c - 1) + 1 := by omega
    change diff1 g (0 + P * c) = diff1 g 0 + 1
    rw [zero_add]
    conv_lhs => rw [hsub1]
    rw [diff1_succ, diff1_zero]
    have hg0 : g 0 = 1 := by
      dsimp only [g, r]
      rw [divStep_eq_of_lt c _ 0 hc, divStep_eq_of_lt b _ 0 hb, divStep_eq_of_lt a _ 0 ha]
      simp [delta0]
    have hg_top : g (P * c) = g 0 + ∑ j ∈ Finset.range P, r ((j + 1) * c) := by
      simpa using divStep_add_mul c hc r 0 P
    have hg_prev : g (P * c - 1) = ∑ j ∈ Finset.range P, r ((j + 1) * c - 1) := by
      have hP1 : P = (P - 1) + 1 := by omega
      have hrew : P * c - 1 = (c - 1) + (P - 1) * c := by
        have : P * c = c + (P - 1) * c := by
          conv_lhs => rw [hP1]
          ring
        omega
      dsimp only [g]
      rw [hrew, divStep_add_mul c hc r (c - 1) (P - 1)]
      rw [divStep_eq_of_lt c r (c - 1) (by omega)]
      conv_rhs => rw [hP1]
      rw [Finset.sum_range_succ']
      simp only [zero_add, one_mul, add_comm]
      congr 1
      refine Finset.sum_congr rfl (fun j _ => ?_)
      congr 1
      have : (j + 1 + 1) * c = c + (j + 1) * c := by ring
      have : (1 + (j + 1)) * c = c + (j + 1) * c := by ring
      omega
    rw [← hsub1, hg_top, hg_prev, hg0]
    have hdiff : ∑ j ∈ Finset.range P, r ((j + 1) * c) - ∑ j ∈ Finset.range P, r ((j + 1) * c - 1) =
        ∑ j ∈ Finset.range P, dr (((P * c - 1) + (j + 1) * c) % P) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have hpos : 0 < (j + 1) * c := Nat.mul_pos (Nat.succ_pos j) hc
      have h1 : (j + 1) * c = ((j + 1) * c - 1) + 1 := by omega
      have h2 : r ((j + 1) * c) - r ((j + 1) * c - 1) = dr ((j + 1) * c - 1) := by
        dsimp only [dr]; nth_rw 1 [h1]
      rw [h2, periodic_mod P hP dr hdr_per ((j + 1) * c - 1)]
      congr 1
      have hmod : ((j + 1) * c - 1) + P * c = (P * c - 1) + (j + 1) * c := by omega
      have : (((j + 1) * c - 1) + P * c) % P = ((j + 1) * c - 1) % P := by
        have hmul : P * c = c * P := Nat.mul_comm P c
        rw [hmul, Nat.add_mul_mod_self_right]
      rw [← this, hmod]
    have hsum1 : ∑ j ∈ Finset.range P, dr (((P * c - 1) + (j + 1) * c) % P) = 1 := by
      rw [sum_mod_bij P (P * c - 1) c hP hcop dr, hsum_dr]
    linarith
  | succ m =>
    change diff1 g (m + 1 + P * c) = diff1 g (m + 1) + 1
    have h1 : m + 1 + P * c = (m + P * c) + 1 := by omega
    rw [h1, diff1_succ, diff1_succ, ← h1]
    dsimp only [g]
    rw [divStep_add_mul c hc r (m + 1) P, divStep_add_mul c hc r m P]
    have hdiff : (∑ j ∈ Finset.range P, r (m + 1 + (j + 1) * c)) -
        (∑ j ∈ Finset.range P, r (m + (j + 1) * c)) =
        ∑ j ∈ Finset.range P, dr ((m + (j + 1) * c) % P) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have hidx : m + 1 + (j + 1) * c = (m + (j + 1) * c) + 1 := by omega
      rw [hidx]
      change dr (m + (j + 1) * c) = dr ((m + (j + 1) * c) % P)
      exact periodic_mod P hP dr hdr_per (m + (j + 1) * c)
    have hsum1 : ∑ j ∈ Finset.range P, dr ((m + (j + 1) * c) % P) = 1 := by
      rw [sum_mod_bij P m c hP hcop dr, hsum_dr]
    linarith

theorem linear_of_period (P : ℕ) (hP : 0 < P) (f : ℕ → ℤ) (hper : ∀ n, f (n + P) = f n + 1) (n : ℕ) :
    f n = f (n % P) + (n / P : ℕ) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hlt : n < P
    · rw [Nat.mod_eq_of_lt hlt, Nat.div_eq_of_lt hlt]; simp
    · have hge : P ≤ n := by omega
      have heq : n = (n - P) + P := by omega
      conv_lhs => rw [heq]
      rw [hper (n - P), ih (n - P) (by omega)]
      have hmod : n % P = (n - P) % P := by
        conv_lhs => rw [heq]; rw [Nat.add_mod_right]
      have hdiv : n / P = (n - P) / P + 1 := by
        conv_lhs => rw [heq]; rw [Nat.add_div_right _ hP]
      rw [hmod, hdiv]
      push_cast
      ring

theorem triple_bounds_of_period (P N : ℕ) (L U : ℤ) (hP : 0 < P) (f : ℕ → ℤ)
    (hper : ∀ n, f (n + P) = f n + 1)
    (hL : ∀ r < P, -L ≤ f r)
    (hU : ∀ r < P, f r ≤ U)
    (hnonneg : ∀ n, N < n → n ≤ N + P → 0 ≤ f n) :
    (∀ n, N < n → 0 ≤ f n) ∧
    (∀ n, ((n / P : ℕ) : ℤ) - L ≤ f n) ∧
    (∀ n, f n ≤ ((n / P : ℕ) : ℤ) + U) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases hle : n ≤ N + P
      · exact hnonneg n hn hle
      · have heq : n = (n - P) + P := by omega
        rw [heq, hper (n - P)]
        have hprev := ih (n - P) (by omega) (by omega)
        linarith
  · intro n
    rw [linear_of_period P hP f hper n]
    have := hL (n % P) (Nat.mod_lt n hP)
    linarith
  · intro n
    rw [linear_of_period P hP f hper n]
    have := hU (n % P) (Nat.mod_lt n hP)
    linarith

theorem conv_comm (f g : ℕ → ℤ) (n : ℕ) : conv f g n = conv g f n := by
  unfold conv
  rw [← Finset.sum_range_reflect (fun k => f k * g (n - k)) (n + 1)]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have hlt : k < n + 1 := Finset.mem_range.mp hk
  have hsub1 : n + 1 - 1 - k = n - k := by omega
  have hsub2 : n - (n - k) = k := by omega
  rw [hsub1, hsub2, mul_comm]

theorem conv_delta0_left (g : ℕ → ℤ) (n : ℕ) : conv delta0 g n = g n := by
  unfold conv
  rw [Finset.sum_eq_single 0]
  · simp [delta0]
  · intro k _ hk; simp [delta0, hk]
  · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (Nat.succ_pos n))

theorem conv_diff1_left (f g : ℕ → ℤ) (n : ℕ) :
    conv (diff1 f) g n = diff1 (conv f g) n := by
  cases n with
  | zero =>
    simp [conv, diff1]
  | succ m =>
    rw [diff1_succ]
    unfold conv
    rw [Finset.sum_range_succ' (fun k => diff1 f k * g (m + 1 - k)) (m + 1)]
    rw [Finset.sum_range_succ' (fun k => f k * g (m + 1 - k)) (m + 1)]
    simp only [Nat.sub_zero, diff1_zero]
    have h1 : ∑ k ∈ Finset.range (m + 1), diff1 f (k + 1) * g (m + 1 - (k + 1)) =
        (∑ k ∈ Finset.range (m + 1), f (k + 1) * g (m - k)) -
        (∑ k ∈ Finset.range (m + 1), f k * g (m - k)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      have hsub : m + 1 - (k + 1) = m - k := by omega
      rw [hsub, diff1_succ]
      ring
    have h2 : ∑ k ∈ Finset.range (m + 1), f (k + 1) * g (m + 1 - (k + 1)) =
        ∑ k ∈ Finset.range (m + 1), f (k + 1) * g (m - k) := by
      refine Finset.sum_congr rfl (fun k _ => ?_)
      have hsub : m + 1 - (k + 1) = m - k := by omega
      rw [hsub]
    rw [h1, h2]
    ring

theorem conv_divStep_left (d : ℕ) (f g : ℕ → ℤ) (n : ℕ) :
    conv (divStep d f) g n = divStep d (conv f g) n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hcond : 0 < d ∧ d ≤ n
    · rw [divStep_eq_add d (conv f g) n hcond.1 hcond.2]
      rw [← ih (n - d) (Nat.sub_lt (Nat.lt_of_lt_of_le hcond.1 hcond.2) hcond.1)]
      unfold conv
      have hsplit : ∑ k ∈ Finset.range (n + 1), divStep d f k * g (n - k) =
          (∑ k ∈ Finset.range (n + 1), f k * g (n - k)) +
          (∑ k ∈ Finset.range (n + 1), (if d ≤ k then divStep d f (k - d) * g (n - k) else 0)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        by_cases hdk : d ≤ k
        · simp only [hdk, ↓reduceIte]
          rw [divStep_eq_add d f k hcond.1 hdk]; ring
        · simp only [hdk, ↓reduceIte, add_zero]
          rw [divStep_eq_of_lt d f k (by omega)]
      rw [hsplit]
      congr 1
      have hshift : ∑ k ∈ Finset.range (n + 1), (if d ≤ k then divStep d f (k - d) * g (n - k) else 0) =
          ∑ j ∈ Finset.range (n - d + 1), divStep d f j * g (n - d - j) := by
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun k _ => k - d) ?_ ?_ ?_ ?_
        · intro k hk
          simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
          omega
        · intro k1 hk1 k2 hk2 heq
          simp only [Finset.mem_filter] at hk1 hk2
          omega
        · intro j hj
          simp only [Finset.mem_range] at hj
          refine ⟨j + d, ?_, by omega⟩
          simp only [Finset.mem_filter, Finset.mem_range]
          omega
        · intro k hk
          simp only [Finset.mem_filter] at hk
          congr 2; omega
      exact hshift
    · rw [divStep_eq_self d (conv f g) n hcond]
      unfold conv
      refine Finset.sum_congr rfl (fun k hk => ?_)
      have hlt : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hcondk : ¬ (0 < d ∧ d ≤ k) := fun hc => hcond ⟨hc.1, le_trans hc.2 hlt⟩
      rw [divStep_eq_self d f k hcondk]

theorem conv_divSteps_left (ds : List ℕ) (f g : ℕ → ℤ) (n : ℕ) :
    conv (divSteps ds f) g n = divSteps ds (conv f g) n := by
  induction ds generalizing f n with
  | nil => rfl
  | cons d ds ih =>
    rw [divSteps_cons, divSteps_cons, ih (divStep d f) n]
    exact divSteps_congr ds (conv (divStep d f) g) (divStep d (conv f g)) (conv_divStep_left d f g) n

theorem conv_divSteps_both (ds1 ds2 : List ℕ) (f g : ℕ → ℤ) (n : ℕ) :
    conv (divSteps ds1 f) (divSteps ds2 g) n = divSteps (ds1 ++ ds2) (conv f g) n := by
  rw [divSteps_append, conv_comm, conv_divSteps_left]
  exact divSteps_congr ds2 (conv g (divSteps ds1 f)) (divSteps ds1 (conv f g))
    (fun m => by rw [conv_comm, conv_divSteps_left]) n

theorem conv_diffPow_both (r1 r2 : ℕ) (f g : ℕ → ℤ) (n : ℕ) :
    conv (diffPow r1 f) (diffPow r2 g) n = diffPow (r1 + r2) (conv f g) n := by
  induction r1 generalizing n with
  | zero =>
    rw [zero_add]
    induction r2 generalizing n with
    | zero => rfl
    | succ r2 ih2 =>
      rw [conv_comm]
      change conv (diff1 (diffPow r2 g)) f n = diff1 (diffPow r2 (conv f g)) n
      rw [conv_diff1_left]
      cases n with
      | zero => rw [diff1_zero, diff1_zero, conv_comm]; exact ih2 0
      | succ m =>
        rw [diff1_succ, diff1_succ, conv_comm (diffPow r2 g) f (m + 1), conv_comm (diffPow r2 g) f m]
        exact congrArg₂ (· - ·) (ih2 (m + 1)) (ih2 m)
  | succ r1 ih1 =>
    have hadd : r1 + 1 + r2 = (r1 + r2) + 1 := by omega
    rw [hadd]
    change conv (diff1 (diffPow r1 f)) (diffPow r2 g) n = diff1 (diffPow (r1 + r2) (conv f g)) n
    rw [conv_diff1_left]
    cases n with
    | zero => rw [diff1_zero, diff1_zero, ih1 0]
    | succ m => rw [diff1_succ, diff1_succ, ih1 (m + 1), ih1 m]

theorem divSteps_perm (ds1 ds2 : List ℕ) (hperm : ds1.Perm ds2) (a : ℕ → ℤ) (n : ℕ) :
    divSteps ds1 a n = divSteps ds2 a n := by
  induction hperm generalizing a n with
  | nil => rfl
  | cons d _ ih => exact ih (divStep d a) n
  | swap d1 d2 ds =>
    rw [divSteps_cons, divSteps_cons, divSteps_cons, divSteps_cons]
    exact divSteps_congr ds (divStep d1 (divStep d2 a)) (divStep d2 (divStep d1 a)) (divStep_comm d1 d2 a) n
  | trans _ _ ih1 ih2 => exact Eq.trans (ih1 a n) (ih2 a n)

-- Universal convolution lower bound!
theorem conv_lower_bound (F G UF UG LF LG : ℕ → ℤ) (NF NG AF AG : ℕ) (SF SG : ℤ)
    (hF_pos : ∀ n, NF < n → 0 ≤ F n)
    (hG_pos : ∀ n, NG < n → 0 ≤ G n)
    (hSF : ∑ k ∈ Finset.range (NF + 1), max 0 (-F k) ≤ SF)
    (hSG : ∑ k ∈ Finset.range (NG + 1), max 0 (-G k) ≤ SG)
    (hUF : ∀ n, F n ≤ UF n) (hUF_mono : ∀ a b, a ≤ b → UF a ≤ UF b) (hUF_nn : ∀ n, 0 ≤ UF n)
    (hUG : ∀ n, G n ≤ UG n) (hUG_mono : ∀ a b, a ≤ b → UG a ≤ UG b) (hUG_nn : ∀ n, 0 ≤ UG n)
    (hLF : ∀ n, AF ≤ n → LF (n - AF) ≤ F n) (hLF_nn : ∀ r, 0 ≤ LF r)
    (hLG : ∀ n, AG ≤ n → LG (n - AG) ≤ G n) (hLG_nn : ∀ r, 0 ≤ LG r)
    (hAF : NF < AF) (hAG : NG < AG)
    (m : ℕ) (hm : AF + AG ≤ m) :
    (∑ r ∈ Finset.range (m - AF - AG + 1), LF r * LG (m - AF - AG - r)) - SF * UG m - SG * UF m ≤
      conv F G m := by
  unfold conv
  let midS := Finset.Icc AF (m - AG)
  let lowS := Finset.range (NF + 1)
  let highS := (Finset.range (m + 1)).filter (fun k => m - NG ≤ k)
  -- For every k ∈ range (m + 1):
  --   if k ∈ midS: F k * G (m - k) ≥ LF (k - AF) * LG (m - k - AG) ≥ 0
  --   if k ∈ lowS: F k * G (m - k) ≥ -(max 0 (-F k)) * UG m
  --   if k ∈ highS: F k * G (m - k) ≥ -(max 0 (-G (m - k))) * UF m
  --   otherwise: F k ≥ 0 and G (m - k) ≥ 0, so F k * G (m - k) ≥ 0!
  -- And midS, lowS, highS are pairwise disjoint!
  have hterm : ∀ k ∈ Finset.range (m + 1),
      (if AF ≤ k ∧ k ≤ m - AG then LF (k - AF) * LG (m - k - AG) else 0)
      - (if k ≤ NF then max 0 (-F k) * UG m else 0)
      - (if m - NG ≤ k then max 0 (-G (m - k)) * UF m else 0) ≤ F k * G (m - k) := by
    intro k hk
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    by_cases hmid : AF ≤ k ∧ k ≤ m - AG
    · have hnot1 : ¬ (k ≤ NF) := by omega
      have hnot2 : ¬ (m - NG ≤ k) := by omega
      simp only [hmid, and_self, ↓reduceIte, hnot1, hnot2, sub_zero]
      exact mul_le_mul (hLF k hmid.1) (hLG (m - k) (by omega)) (hLG_nn _)
        (le_trans (hLF_nn _) (hLF k hmid.1))
    · simp only [hmid, ↓reduceIte, zero_sub]
      by_cases hlo : k ≤ NF
      · have hnot2 : ¬ (m - NG ≤ k) := by omega
        simp only [hlo, ↓reduceIte, hnot2, sub_zero]
        have hG_nn : 0 ≤ G (m - k) := hG_pos (m - k) (by omega)
        have hG_le : G (m - k) ≤ UG m := le_trans (hUG (m - k)) (hUG_mono (m - k) m (Nat.sub_le m k))
        by_cases hFk : 0 ≤ F k
        · have : 0 ≤ F k * G (m - k) := mul_nonneg hFk hG_nn
          have : 0 ≤ max 0 (-F k) * UG m := mul_nonneg (le_max_left 0 _) (hUG_nn m)
          linarith
        · have hmax : max 0 (-F k) = -F k := max_eq_right (by linarith)
          rw [hmax]
          nlinarith
      · by_cases hhi : m - NG ≤ k
        · simp only [hlo, ↓reduceIte, hhi, neg_zero, zero_sub]
          have hF_nn : 0 ≤ F k := hF_pos k (by omega)
          have hF_le : F k ≤ UF m := le_trans (hUF k) (hUF_mono k m hkm)
          by_cases hGk : 0 ≤ G (m - k)
          · have : 0 ≤ F k * G (m - k) := mul_nonneg hF_nn hGk
            have : 0 ≤ max 0 (-G (m - k)) * UF m := mul_nonneg (le_max_left 0 _) (hUF_nn m)
            linarith
          · have hmax : max 0 (-G (m - k)) = -G (m - k) := max_eq_right (by linarith)
            rw [hmax]
            nlinarith
        · simp only [hlo, hhi, ↓reduceIte, neg_zero, sub_zero]
          exact mul_nonneg (hF_pos k (by omega)) (hG_pos (m - k) (by omega))
  have hsum := Finset.sum_le_sum hterm
  simp only [Finset.sum_sub_distrib] at hsum
  -- Evaluate the 3 sums!
  have h1 : ∑ k ∈ Finset.range (m + 1), (if AF ≤ k ∧ k ≤ m - AG then LF (k - AF) * LG (m - k - AG) else 0) =
      ∑ r ∈ Finset.range (m - AF - AG + 1), LF r * LG (m - AF - AG - r) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun k _ => k - AF) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢; omega
    · intro k1 hk1 k2 hk2 heq; simp only [Finset.mem_filter] at hk1 hk2; omega
    · intro r hr; simp only [Finset.mem_range] at hr
      refine ⟨r + AF, ?_, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_range]; omega
    · intro k hk; simp only [Finset.mem_filter] at hk
      congr 2; omega
  have h2 : ∑ k ∈ Finset.range (m + 1), (if k ≤ NF then max 0 (-F k) * UG m else 0) ≤ SF * UG m := by
    rw [← Finset.sum_filter]
    have hfilt : (Finset.range (m + 1)).filter (fun k => k ≤ NF) = Finset.range (NF + 1) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hfilt, ← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right hSF (hUG_nn m)
  have h3 : ∑ k ∈ Finset.range (m + 1), (if m - NG ≤ k then max 0 (-G (m - k)) * UF m else 0) ≤ SG * UF m := by
    rw [← Finset.sum_filter]
    have heq : ∑ k ∈ (Finset.range (m + 1)).filter (fun k => m - NG ≤ k), max 0 (-G (m - k)) * UF m =
        ∑ j ∈ Finset.range (NG + 1), max 0 (-G j) * UF m := by
      refine Finset.sum_bij (fun k _ => m - k) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢; omega
      · intro k1 hk1 k2 hk2 heq; simp only [Finset.mem_filter, Finset.mem_range] at hk1 hk2; omega
      · intro j hj; simp only [Finset.mem_range] at hj
        refine ⟨m - j, ?_, by omega⟩
        simp only [Finset.mem_filter, Finset.mem_range]; omega
      · intro k _; rfl
    rw [heq, ← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right hSG (hUF_nn m)
  linarith

-- Universal convolution upper bound (when F ≤ UF, G ≤ UG, and F, G ≥ 0 or we bound by |F|, |G|?
-- Wait: in conv F G m, if F(k) < 0 and G(m-k) < 0, F(k)*G(m-k) > 0!
-- For m > NF + NG, NEVER are both F(k) < 0 and G(m-k) < 0 simultaneously!
-- Even simpler: if ∀ n, F n ≤ UF n (with UF ≥ 0) and ∀ n, G n ≤ UG n (with UG ≥ 0)
-- AND F n ≥ 0 for n > NF, G n ≥ 0 for n > NG:
-- Then for ALL m > NF + NG, F(k)*G(m-k) ≤ UF(k)*UG(m-k) for EVERY k ≤ m!
theorem conv_upper_bound (F G UF UG : ℕ → ℤ) (NF NG : ℕ)
    (hF_pos : ∀ n, NF < n → 0 ≤ F n)
    (hG_pos : ∀ n, NG < n → 0 ≤ G n)
    (hUF : ∀ n, F n ≤ UF n) (hUF_nn : ∀ n, 0 ≤ UF n)
    (hUG : ∀ n, G n ≤ UG n) (hUG_nn : ∀ n, 0 ≤ UG n)
    (m : ℕ) (hm : NF + NG < m) :
    conv F G m ≤ ∑ k ∈ Finset.range (m + 1), UF k * UG (m - k) := by
  unfold conv
  refine Finset.sum_le_sum (fun k hk => ?_)
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  by_cases hFk : 0 ≤ F k
  · by_cases hGk : 0 ≤ G (m - k)
    · exact mul_le_mul (hUF k) (hUG (m - k)) hGk (hUF_nn k)
    · have : F k * G (m - k) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hFk (le_of_not_ge hGk)
      exact le_trans this (mul_nonneg (hUF_nn k) (hUG_nn (m - k)))
  · have hkle : k ≤ NF := by
      by_contra h; exact hFk (hF_pos k (by omega))
    have hG_nn : 0 ≤ G (m - k) := hG_pos (m - k) (by omega)
    have : F k * G (m - k) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hFk) hG_nn
    exact le_trans this (mul_nonneg (hUF_nn k) (hUG_nn (m - k)))

-- Exact polynomial sum bounds for p = 1, 3, 7!
theorem sum_r_mul_sub_eq (D : ℕ) :
    6 * ∑ r ∈ Finset.range (D + 1), (r : ℤ) * ((D - r : ℕ) : ℤ) =
      (D : ℤ) * ((D : ℤ) - 1) * ((D : ℤ) + 1) := by
  induction D with
  | zero => simp
  | succ D ih =>
    rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, Nat.cast_zero, mul_zero, add_zero]
    have hstep : ∑ r ∈ Finset.range (D + 1), (r : ℤ) * ((D + 1 - r : ℕ) : ℤ) =
        (∑ r ∈ Finset.range (D + 1), (r : ℤ) * ((D - r : ℕ) : ℤ)) +
        ∑ r ∈ Finset.range (D + 1), (r : ℤ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun r hr => ?_)
      have hle : r ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hsub : D + 1 - r = (D - r) + 1 := by omega
      rw [hsub]; push_cast; ring
    have hlin : 2 * ∑ r ∈ Finset.range (D + 1), (r : ℤ) = (D : ℤ) * ((D : ℤ) + 1) := by
      clear ih hstep
      induction D with
      | zero => simp
      | succ d ihd =>
        rw [Finset.sum_range_succ, mul_add, ihd]; push_cast; ring
    rw [hstep, mul_add, ih]
    push_cast
    linarith

theorem sum_r3_mul_sub3_ge (D : ℕ) (hD : 50 ≤ D) :
    (D : ℤ) ^ 7 ≤ 320 * ∑ r ∈ Finset.range (D + 1), ((r : ℤ) ^ 3 * ((D - r : ℕ) : ℤ) ^ 3) := by
  -- Middle interval [3*D/10, 7*D/10]: wait, use [3*D/8, 5*D/8] -> (15/64)^3 * (1/4) = 3375/1048576 = 1/310.7!
  -- Even better: [D/4, 3*D/4] -> (3/16)^3 * (1/2) = 27/8192 = 1/303.4 < 1/320!!
  let lo := D / 4 + 1
  let hi := 3 * D / 4
  have hsub : Finset.Icc lo hi ⊆ Finset.range (D + 1) := by
    intro r hr
    simp only [Finset.mem_Icc, Finset.mem_range] at hr ⊢
    omega
  have hge1 : ∑ r ∈ Finset.Icc lo hi, ((r : ℤ) ^ 3 * ((D - r : ℕ) : ℤ) ^ 3) ≤
      ∑ r ∈ Finset.range (D + 1), ((r : ℤ) ^ 3 * ((D - r : ℕ) : ℤ) ^ 3) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun r _ _ => by positivity)
  have hcard : (D : ℤ) / 2 - 2 ≤ ((Finset.Icc lo hi).card : ℤ) := by
    rw [Nat.card_Icc]
    dsimp only [lo, hi]
    omega
  -- On [lo, hi]: 4*r ≥ D and 4*(D - r) ≥ D, AND in fact 16 * r * (D - r) ≥ 3 * D^2!
  have hterm : ∀ r ∈ Finset.Icc lo hi,
      ((3 : ℤ) * (D : ℤ) ^ 2) ^ 3 ≤ (16 : ℤ) ^ 3 * ((r : ℤ) ^ 3 * ((D - r : ℕ) : ℤ) ^ 3) := by
    intro r hr
    simp only [Finset.mem_Icc] at hr
    have h1 : (D : ℤ) ≤ 4 * (r : ℤ) := by dsimp only [lo] at hr; omega
    have h2 : 4 * (r : ℤ) ≤ 3 * (D : ℤ) := by dsimp only [hi] at hr; omega
    have hsub_r : ((D - r : ℕ) : ℤ) = (D : ℤ) - (r : ℤ) := by
      have : r ≤ D := by dsimp only [hi] at hr; omega
      omega
    rw [hsub_r]
    have hquad : 3 * (D : ℤ) ^ 2 ≤ 16 * (r : ℤ) * ((D : ℤ) - (r : ℤ)) := by
      have hfac : 16 * (r : ℤ) * ((D : ℤ) - (r : ℤ)) - 3 * (D : ℤ) ^ 2 =
          (4 * (r : ℤ) - (D : ℤ)) * (3 * (D : ℤ) - 4 * (r : ℤ)) := by ring
      nlinarith
    have hpow : (3 * (D : ℤ) ^ 2) ^ 3 ≤ (16 * (r : ℤ) * ((D : ℤ) - (r : ℤ))) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hquad 3
    calc ((3 : ℤ) * (D : ℤ) ^ 2) ^ 3
        ≤ (16 * (r : ℤ) * ((D : ℤ) - (r : ℤ))) ^ 3 := hpow
      _ = (16 : ℤ) ^ 3 * ((r : ℤ) ^ 3 * ((D : ℤ) - (r : ℤ)) ^ 3) := by ring
  have hsum_lo : ((Finset.Icc lo hi).card : ℤ) * ((3 : ℤ) * (D : ℤ) ^ 2) ^ 3 ≤
      (16 : ℤ) ^ 3 * ∑ r ∈ Finset.Icc lo hi, ((r : ℤ) ^ 3 * ((D - r : ℕ) : ℤ) ^ 3) := by
    rw [Finset.mul_sum]
    calc ((Finset.Icc lo hi).card : ℤ) * ((3 : ℤ) * (D : ℤ) ^ 2) ^ 3
        = ∑ _r ∈ Finset.Icc lo hi, ((3 : ℤ) * (D : ℤ) ^ 2) ^ 3 := by simp
      _ ≤ ∑ r ∈ Finset.Icc lo hi, (16 : ℤ) ^ 3 * ((r : ℤ) ^ 3 * ((D - r : ℕ) : ℤ) ^ 3) :=
        Finset.sum_le_sum hterm
  -- Wait: card = hi + 1 - lo ≥ (3*D/4) - (D/4) ≥ D/2 - 1!
  have hcard2 : (D : ℤ) - 2 ≤ 2 * ((Finset.Icc lo hi).card : ℤ) := by
    rw [Nat.card_Icc]; dsimp only [lo, hi]; omega
  have hD_int : (50 : ℤ) ≤ (D : ℤ) := by exact_mod_cast hD
  have hnum : (2 * (16 : ℤ) ^ 3) * (D : ℤ) ^ 7 ≤ 320 * ((D : ℤ) - 2) * ((3 : ℤ) * (D : ℤ) ^ 2) ^ 3 := by
    have hD6 : 0 ≤ (D : ℤ) ^ 6 := by positivity
    have hlin : (2 * (16 : ℤ) ^ 3) * (D : ℤ) ≤ 320 * ((D : ℤ) - 2) * (3 : ℤ) ^ 3 := by linarith
    calc (2 * (16 : ℤ) ^ 3) * (D : ℤ) ^ 7
        = ((2 * (16 : ℤ) ^ 3) * (D : ℤ)) * (D : ℤ) ^ 6 := by ring
      _ ≤ (320 * ((D : ℤ) - 2) * (3 : ℤ) ^ 3) * (D : ℤ) ^ 6 := mul_le_mul_of_nonneg_right hlin hD6
      _ = 320 * ((D : ℤ) - 2) * ((3 : ℤ) * (D : ℤ) ^ 2) ^ 3 := by ring
  have hstep1 : 320 * ((D : ℤ) - 2) * ((3 : ℤ) * (D : ℤ) ^ 2) ^ 3 ≤
      2 * 320 * (((Finset.Icc lo hi).card : ℤ) * ((3 : ℤ) * (D : ℤ) ^ 2) ^ 3) := by
    have hpos : 0 ≤ ((3 : ℤ) * (D : ℤ) ^ 2) ^ 3 := by positivity
    nlinarith
  have hstep2 : 2 * 320 * (((Finset.Icc lo hi).card : ℤ) * ((3 : ℤ) * (D : ℤ) ^ 2) ^ 3) ≤
      (2 * (16 : ℤ) ^ 3) * (320 * ∑ r ∈ Finset.range (D + 1), ((r : ℤ) ^ 3 * ((D - r : ℕ) : ℤ) ^ 3)) := by
    have : 2 * 320 * (((Finset.Icc lo hi).card : ℤ) * ((3 : ℤ) * (D : ℤ) ^ 2) ^ 3) ≤
        2 * 320 * ((16 : ℤ) ^ 3 * ∑ r ∈ Finset.Icc lo hi, ((r : ℤ) ^ 3 * ((D - r : ℕ) : ℤ) ^ 3)) := by
      nlinarith
    nlinarith
  have hpos16 : (0 : ℤ) < 2 * (16 : ℤ) ^ 3 := by positivity
  nlinarith

theorem sum_r7_mul_sub7_ge (D : ℕ) (hD : 100 ≤ D) :
    (D : ℤ) ^ 15 ≤ 120000 * ∑ r ∈ Finset.range (D + 1), ((r : ℤ) ^ 7 * ((D - r : ℕ) : ℤ) ^ 7) := by
  let lo := 3 * D / 8 + 1
  let hi := 5 * D / 8
  have hsub : Finset.Icc lo hi ⊆ Finset.range (D + 1) := by
    intro r hr; simp only [Finset.mem_Icc, Finset.mem_range] at hr ⊢; omega
  have hge1 : ∑ r ∈ Finset.Icc lo hi, ((r : ℤ) ^ 7 * ((D - r : ℕ) : ℤ) ^ 7) ≤
      ∑ r ∈ Finset.range (D + 1), ((r : ℤ) ^ 7 * ((D - r : ℕ) : ℤ) ^ 7) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun r _ _ => by positivity)
  have hcard : (D : ℤ) - 4 ≤ 4 * ((Finset.Icc lo hi).card : ℤ) := by
    rw [Nat.card_Icc]; dsimp only [lo, hi]; omega
  have hterm : ∀ r ∈ Finset.Icc lo hi,
      ((15 : ℤ) * (D : ℤ) ^ 2) ^ 7 ≤ (64 : ℤ) ^ 7 * ((r : ℤ) ^ 7 * ((D - r : ℕ) : ℤ) ^ 7) := by
    intro r hr
    simp only [Finset.mem_Icc] at hr
    have h1 : 3 * (D : ℤ) ≤ 8 * (r : ℤ) := by dsimp only [lo] at hr; omega
    have h2 : 8 * (r : ℤ) ≤ 5 * (D : ℤ) := by dsimp only [hi] at hr; omega
    have hsub_r : ((D - r : ℕ) : ℤ) = (D : ℤ) - (r : ℤ) := by
      have : r ≤ D := by dsimp only [hi] at hr; omega
      omega
    rw [hsub_r]
    have hquad : 15 * (D : ℤ) ^ 2 ≤ 64 * (r : ℤ) * ((D : ℤ) - (r : ℤ)) := by
      have hfac : 64 * (r : ℤ) * ((D : ℤ) - (r : ℤ)) - 15 * (D : ℤ) ^ 2 =
          (8 * (r : ℤ) - 3 * (D : ℤ)) * (5 * (D : ℤ) - 8 * (r : ℤ)) := by ring
      nlinarith
    have hpow : (15 * (D : ℤ) ^ 2) ^ 7 ≤ (64 * (r : ℤ) * ((D : ℤ) - (r : ℤ))) ^ 7 :=
      pow_le_pow_left₀ (by positivity) hquad 7
    calc ((15 : ℤ) * (D : ℤ) ^ 2) ^ 7
        ≤ (64 * (r : ℤ) * ((D : ℤ) - (r : ℤ))) ^ 7 := hpow
      _ = (64 : ℤ) ^ 7 * ((r : ℤ) ^ 7 * ((D : ℤ) - (r : ℤ)) ^ 7) := by ring
  have hsum_lo : ((Finset.Icc lo hi).card : ℤ) * ((15 : ℤ) * (D : ℤ) ^ 2) ^ 7 ≤
      (64 : ℤ) ^ 7 * ∑ r ∈ Finset.Icc lo hi, ((r : ℤ) ^ 7 * ((D - r : ℕ) : ℤ) ^ 7) := by
    rw [Finset.mul_sum]
    calc ((Finset.Icc lo hi).card : ℤ) * ((15 : ℤ) * (D : ℤ) ^ 2) ^ 7
        = ∑ _r ∈ Finset.Icc lo hi, ((15 : ℤ) * (D : ℤ) ^ 2) ^ 7 := by simp
      _ ≤ ∑ r ∈ Finset.Icc lo hi, (64 : ℤ) ^ 7 * ((r : ℤ) ^ 7 * ((D - r : ℕ) : ℤ) ^ 7) :=
        Finset.sum_le_sum hterm
  -- 15^7 = 170859375, 4 * 64^7 = 17592186044416, 17592186044416 / 120000 = 146601550.37
  -- For D ≥ 100: (D - 4) * 15^7 ≥ 0.96 * D * 170859375 = 164025000 * D > 146601551 * D!
  have hD_int : (100 : ℤ) ≤ (D : ℤ) := by exact_mod_cast hD
  have hnum : (4 * (64 : ℤ) ^ 7) * (D : ℤ) ^ 15 ≤ 120000 * ((D : ℤ) - 4) * ((15 : ℤ) * (D : ℤ) ^ 2) ^ 7 := by
    have hD14 : 0 ≤ (D : ℤ) ^ 14 := by positivity
    have hlin : (4 * (64 : ℤ) ^ 7) * (D : ℤ) ≤ 120000 * ((D : ℤ) - 4) * (15 : ℤ) ^ 7 := by linarith
    calc (4 * (64 : ℤ) ^ 7) * (D : ℤ) ^ 15
        = ((4 * (64 : ℤ) ^ 7) * (D : ℤ)) * (D : ℤ) ^ 14 := by ring
      _ ≤ (120000 * ((D : ℤ) - 4) * (15 : ℤ) ^ 7) * (D : ℤ) ^ 14 := mul_le_mul_of_nonneg_right hlin hD14
      _ = 120000 * ((D : ℤ) - 4) * ((15 : ℤ) * (D : ℤ) ^ 2) ^ 7 := by ring
  have hstep1 : 120000 * ((D : ℤ) - 4) * ((15 : ℤ) * (D : ℤ) ^ 2) ^ 7 ≤
      4 * 120000 * (((Finset.Icc lo hi).card : ℤ) * ((15 : ℤ) * (D : ℤ) ^ 2) ^ 7) := by
    have hpos : 0 ≤ ((15 : ℤ) * (D : ℤ) ^ 2) ^ 7 := by positivity
    nlinarith
  have hstep2 : 4 * 120000 * (((Finset.Icc lo hi).card : ℤ) * ((15 : ℤ) * (D : ℤ) ^ 2) ^ 7) ≤
      (4 * (64 : ℤ) ^ 7) * (120000 * ∑ r ∈ Finset.range (D + 1), ((r : ℤ) ^ 7 * ((D - r : ℕ) : ℤ) ^ 7)) := by
    have : 4 * 120000 * (((Finset.Icc lo hi).card : ℤ) * ((15 : ℤ) * (D : ℤ) ^ 2) ^ 7) ≤
        4 * 120000 * ((64 : ℤ) ^ 7 * ∑ r ∈ Finset.Icc lo hi, ((r : ℤ) ^ 7 * ((D - r : ℕ) : ℤ) ^ 7)) := by
      nlinarith
    have h64 : 0 ≤ (4 * (64 : ℤ) ^ 7) * 120000 := by positivity
    nlinarith
  have hpos64 : (0 : ℤ) < 4 * (64 : ℤ) ^ 7 := by positivity
  nlinarith
