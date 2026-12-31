import Init

def delta0 (n : Nat) : Int :=
  if n = 0 then 1 else 0

def diff1 (a : Nat → Int) (n : Nat) : Int :=
  if n = 0 then a 0 else a n - a (n - 1)

def diffPow : Nat → (Nat → Int) → Nat → Int
  | 0, a, n => a n
  | r + 1, a, n => diff1 (diffPow r a) n

def divStep (d : Nat) (a : Nat → Int) (n : Nat) : Int :=
  if h : 0 < d ∧ d ≤ n then
    a n + divStep d a (n - d)
  else
    a n
termination_by n
decreasing_by
  exact Nat.sub_lt (Nat.lt_of_lt_of_le h.1 h.2) h.1

def divSteps (ds : List Nat) (a : Nat → Int) : Nat → Int :=
  ds.foldl (fun acc d => divStep d acc) a

def oddPartsFrom1 : Nat → List Nat
  | 0 => []
  | k + 1 => oddPartsFrom1 k ++ [2 * k + 1]

def oddPartsFrom3 : Nat → List Nat
  | 0 => []
  | 1 => []
  | k + 1 => oddPartsFrom3 k ++ [2 * k + 1]

def qSeq (k : Nat) : Nat → Int :=
  divSteps (oddPartsFrom1 k) delta0

def cSeq (k : Nat) : Nat → Int :=
  divSteps (oddPartsFrom3 k) (diffPow 8 delta0)

theorem divStep_eq_self (d : Nat) (a : Nat → Int) (n : Nat) (h : ¬ (0 < d ∧ d ≤ n)) :
    divStep d a n = a n := by
  rw [divStep]
  simp [h]

theorem divStep_eq_of_lt (d : Nat) (a : Nat → Int) (n : Nat) (h : n < d) :
    divStep d a n = a n :=
  divStep_eq_self d a n (fun h1 => Nat.not_le_of_lt h h1.2)

theorem divStep_eq_add (d : Nat) (a : Nat → Int) (n : Nat) (hd : 0 < d) (hn : d ≤ n) :
    divStep d a n = a n + divStep d a (n - d) := by
  rw [divStep]
  simp [hd, hn]

theorem diff1_zero (a : Nat → Int) : diff1 a 0 = a 0 := rfl

theorem diff1_succ (a : Nat → Int) (m : Nat) : diff1 a (m + 1) = a (m + 1) - a m := by
  simp [diff1]

theorem divSteps_nil (a : Nat → Int) : divSteps [] a = a := rfl

theorem divSteps_cons (d : Nat) (ds : List Nat) (a : Nat → Int) :
    divSteps (d :: ds) a = divSteps ds (divStep d a) := rfl

theorem divSteps_append (ds1 ds2 : List Nat) (a : Nat → Int) :
    divSteps (ds1 ++ ds2) a = divSteps ds2 (divSteps ds1 a) := by
  unfold divSteps
  exact List.foldl_append

theorem divStep_congr (d : Nat) (a b : Nat → Int) (h : ∀ n, a n = b n) (n : Nat) :
    divStep d a n = divStep d b n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hcond : 0 < d ∧ d ≤ n
    · rw [divStep_eq_add d a n hcond.1 hcond.2, divStep_eq_add d b n hcond.1 hcond.2, h n]
      have hlt : n - d < n := Nat.sub_lt (Nat.lt_of_lt_of_le hcond.1 hcond.2) hcond.1
      rw [ih (n - d) hlt]
    · rw [divStep_eq_self d a n hcond, divStep_eq_self d b n hcond, h n]

theorem divSteps_congr (ds : List Nat) (a b : Nat → Int) (h : ∀ n, a n = b n) :
    ∀ n, divSteps ds a n = divSteps ds b n := by
  induction ds generalizing a b with
  | nil => exact h
  | cons d ds ih =>
    intro n
    exact ih (divStep d a) (divStep d b) (divStep_congr d a b h) n

theorem divStep_comm (d1 d2 : Nat) (a : Nat → Int) (n : Nat) :
    divStep d1 (divStep d2 a) n = divStep d2 (divStep d1 a) n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h1 : 0 < d1 ∧ d1 ≤ n
    · by_cases h2 : 0 < d2 ∧ d2 ≤ n
      · rw [divStep_eq_add d1 (divStep d2 a) n h1.1 h1.2]
        rw [divStep_eq_add d2 a n h2.1 h2.2]
        rw [divStep_eq_add d2 (divStep d1 a) n h2.1 h2.2]
        rw [divStep_eq_add d1 a n h1.1 h1.2]
        have hlt1 : n - d1 < n := Nat.sub_lt (Nat.lt_of_lt_of_le h1.1 h1.2) h1.1
        have hlt2 : n - d2 < n := Nat.sub_lt (Nat.lt_of_lt_of_le h2.1 h2.2) h2.1
        rw [ih (n - d1) hlt1, ← ih (n - d2) hlt2]
        by_cases h12 : d2 ≤ n - d1
        · have h21 : d1 ≤ n - d2 := by omega
          rw [divStep_eq_add d2 (divStep d1 a) (n - d1) h2.1 h12]
          rw [divStep_eq_add d1 (divStep d2 a) (n - d2) h1.1 h21]
          have hsub : n - d1 - d2 = n - d2 - d1 := by omega
          have hlt12 : n - d2 - d1 < n := by omega
          rw [hsub, ih (n - d2 - d1) hlt12]
          omega
        · rw [divStep_eq_of_lt d2 (divStep d1 a) (n - d1) (by omega)]
          rw [divStep_eq_of_lt d1 (divStep d2 a) (n - d2) (by omega)]
          omega
      · rw [divStep_eq_add d1 (divStep d2 a) n h1.1 h1.2]
        rw [divStep_eq_self d2 a n h2]
        rw [divStep_eq_self d2 (divStep d1 a) n h2]
        rw [divStep_eq_add d1 a n h1.1 h1.2]
        have hlt1 : n - d1 < n := Nat.sub_lt (Nat.lt_of_lt_of_le h1.1 h1.2) h1.1
        rw [ih (n - d1) hlt1]
        have h2b : ¬ (0 < d2 ∧ d2 ≤ n - d1) := fun hc => h2 ⟨hc.1, Nat.le_trans hc.2 (Nat.sub_le n d1)⟩
        rw [divStep_eq_self d2 (divStep d1 a) (n - d1) h2b]
    · by_cases h2 : 0 < d2 ∧ d2 ≤ n
      · rw [divStep_eq_self d1 (divStep d2 a) n h1]
        rw [divStep_eq_add d2 a n h2.1 h2.2]
        rw [divStep_eq_add d2 (divStep d1 a) n h2.1 h2.2]
        rw [divStep_eq_self d1 a n h1]
        have hlt2 : n - d2 < n := Nat.sub_lt (Nat.lt_of_lt_of_le h2.1 h2.2) h2.1
        rw [← ih (n - d2) hlt2]
        have h1b : ¬ (0 < d1 ∧ d1 ≤ n - d2) := fun hc => h1 ⟨hc.1, Nat.le_trans hc.2 (Nat.sub_le n d2)⟩
        rw [divStep_eq_self d1 (divStep d2 a) (n - d2) h1b]
      · rw [divStep_eq_self d1 (divStep d2 a) n h1, divStep_eq_self d2 a n h2]
        rw [divStep_eq_self d2 (divStep d1 a) n h2, divStep_eq_self d1 a n h1]

theorem diff1_divStep (d : Nat) (a : Nat → Int) (n : Nat) :
    diff1 (divStep d a) n = divStep d (diff1 a) n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero =>
      rw [diff1_zero]
      by_cases hd : 0 < d
      · rw [divStep_eq_of_lt d a 0 hd, divStep_eq_of_lt d (diff1 a) 0 hd, diff1_zero]
      · have h0 : ¬ (0 < d ∧ d ≤ 0) := fun hc => hd hc.1
        rw [divStep_eq_self d a 0 h0, divStep_eq_self d (diff1 a) 0 h0, diff1_zero]
    | succ m =>
      rw [diff1_succ]
      by_cases hcond : 0 < d ∧ d ≤ m + 1
      · rw [divStep_eq_add d a (m + 1) hcond.1 hcond.2]
        rw [divStep_eq_add d (diff1 a) (m + 1) hcond.1 hcond.2]
        rw [diff1_succ]
        by_cases hm : d ≤ m
        · rw [divStep_eq_add d a m hcond.1 hm]
          have hlt : m + 1 - d < m + 1 := Nat.sub_lt (Nat.succ_pos m) hcond.1
          rw [← ih (m + 1 - d) hlt]
          have hsub : m + 1 - d = (m - d) + 1 := by omega
          rw [hsub, diff1_succ]
          omega
        · have heq : m + 1 - d = 0 := by omega
          rw [divStep_eq_of_lt d a m (by omega)]
          have hlt : 0 < m + 1 := Nat.succ_pos m
          rw [heq, ← ih 0 hlt, diff1_zero]
          omega
      · rw [divStep_eq_self d a (m + 1) hcond, divStep_eq_self d (diff1 a) (m + 1) hcond]
        have hcond2 : ¬ (0 < d ∧ d ≤ m) := fun hc => hcond ⟨hc.1, Nat.le_succ_of_le hc.2⟩
        rw [divStep_eq_self d a m hcond2, diff1_succ]

theorem diff1_divSteps (ds : List Nat) (a : Nat → Int) (n : Nat) :
    diff1 (divSteps ds a) n = divSteps ds (diff1 a) n := by
  induction ds generalizing a n with
  | nil => rfl
  | cons d ds ih =>
    rw [divSteps_cons, divSteps_cons, ih (divStep d a) n]
    exact divSteps_congr ds (diff1 (divStep d a)) (divStep d (diff1 a)) (diff1_divStep d a) n

theorem diffPow_divSteps (r : Nat) (ds : List Nat) (a : Nat → Int) (n : Nat) :
    diffPow r (divSteps ds a) n = divSteps ds (diffPow r a) n := by
  induction r generalizing n with
  | zero => rfl
  | succ r ih =>
    change diff1 (diffPow r (divSteps ds a)) n = divSteps ds (diff1 (diffPow r a)) n
    have h1 : diff1 (diffPow r (divSteps ds a)) n = diff1 (divSteps ds (diffPow r a)) n := by
      cases n with
      | zero => rw [diff1_zero, diff1_zero, ih 0]
      | succ m => rw [diff1_succ, diff1_succ, ih (m + 1), ih m]
    rw [h1, diff1_divSteps]

theorem diff1_divStep_one (a : Nat → Int) (n : Nat) :
    diff1 (divStep 1 a) n = a n := by
  cases n with
  | zero =>
    rw [diff1_zero, divStep_eq_of_lt 1 a 0 (by omega)]
  | succ m =>
    rw [diff1_succ, divStep_eq_add 1 a (m + 1) (by omega) (by omega)]
    simp

theorem oddPartsFrom1_eq (k : Nat) (hk : 1 ≤ k) :
    oddPartsFrom1 k = 1 :: oddPartsFrom3 k := by
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => rfl
    | succ m' =>
      change oddPartsFrom1 (m' + 1) ++ [2 * (m' + 1) + 1] = 1 :: (oddPartsFrom3 (m' + 1) ++ [2 * (m' + 1) + 1])
      rw [ih (by omega)]
      rfl

theorem diffPow_congr (r : Nat) (f g : Nat → Int) (hfg : ∀ x, f x = g x) (x : Nat) :
    diffPow r f x = diffPow r g x := by
  induction r generalizing x with
  | zero => exact hfg x
  | succ r ih =>
    cases x with
    | zero => change diff1 (diffPow r f) 0 = diff1 (diffPow r g) 0; rw [diff1_zero, diff1_zero, ih 0]
    | succ m => change diff1 (diffPow r f) (m + 1) = diff1 (diffPow r g) (m + 1); rw [diff1_succ, diff1_succ, ih (m + 1), ih m]

theorem diffPow_succ_shift (r : Nat) (f : Nat → Int) (x : Nat) :
    diffPow (r + 1) f x = diffPow r (diff1 f) x := by
  induction r generalizing x with
  | zero => rfl
  | succ r ih =>
    cases x with
    | zero =>
      change diff1 (diffPow (r + 1) f) 0 = diff1 (diffPow r (diff1 f)) 0
      rw [diff1_zero, diff1_zero, ih 0]
    | succ m =>
      change diff1 (diffPow (r + 1) f) (m + 1) = diff1 (diffPow r (diff1 f)) (m + 1)
      rw [diff1_succ, diff1_succ, ih (m + 1), ih m]

theorem diffPow9_qSeq_eq_cSeq (k : Nat) (hk : 1 ≤ k) (n : Nat) :
    diffPow 9 (qSeq k) n = cSeq k n := by
  unfold qSeq cSeq
  rw [oddPartsFrom1_eq k hk, divSteps_cons]
  rw [diffPow_divSteps]
  apply divSteps_congr
  intro m
  rw [diffPow_succ_shift 8 (divStep 1 delta0) m]
  exact diffPow_congr 8 (diff1 (divStep 1 delta0)) delta0 (diff1_divStep_one delta0) m

theorem cSeq_succ (k : Nat) (hk : 1 ≤ k) (n : Nat) :
    cSeq (k + 1) n = divStep (2 * k + 1) (cSeq k) n := by
  unfold cSeq
  cases k with
  | zero => omega
  | succ m =>
    change divSteps (oddPartsFrom3 (m + 1) ++ [2 * (m + 1) + 1]) (diffPow 8 delta0) n =
      divStep (2 * (m + 1) + 1) (divSteps (oddPartsFrom3 (m + 1)) (diffPow 8 delta0)) n
    rw [divSteps_append]
    rfl

theorem cSeq_rec (k : Nat) (hk : 1 ≤ k) (n : Nat) (hn : 2 * k + 1 ≤ n) :
    cSeq (k + 1) n = cSeq k n + cSeq (k + 1) (n - (2 * k + 1)) := by
  rw [cSeq_succ k hk n, divStep_eq_add (2 * k + 1) (cSeq k) n (by omega) hn]
  rw [← cSeq_succ k hk (n - (2 * k + 1))]

theorem cSeq_eq_of_lt (k : Nat) (hk : 1 ≤ k) (n : Nat) (hn : n < 2 * k + 1) :
    cSeq (k + 1) n = cSeq k n := by
  rw [cSeq_succ k hk n, divStep_eq_of_lt (2 * k + 1) (cSeq k) n hn]

theorem cSeq_eq_of_ge (k1 k2 : Nat) (hk1 : 1 ≤ k1) (hle : k1 ≤ k2) (n : Nat) (hn : n < 2 * k1 + 1) :
    cSeq k2 n = cSeq k1 n := by
  induction hle with
  | refl => rfl
  | step h ih =>
    rename_i m
    have hm1 : 1 ≤ m := Nat.le_trans hk1 h
    have hkm : k1 ≤ m := h
    have hlt : n < 2 * m + 1 := by omega
    rw [cSeq_eq_of_lt m hm1 n hlt, ih]
