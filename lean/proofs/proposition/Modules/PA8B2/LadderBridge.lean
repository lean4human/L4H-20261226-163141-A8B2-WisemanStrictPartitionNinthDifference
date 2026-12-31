import PA8B2.Checker
import PA8B2.Ladder
import PA8B2.LadderCheck
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

def ladVecOk (W N : ℕ) (f : ℕ → ℤ) (v : ℕ) : Prop :=
  v < 2 ^ (N * W) ∧ ∀ i < N, (ladSlot v i W : ℤ) = f i + (2 ^ (W - 1) : ℤ)

theorem ladRepOnes_eq (n W : ℕ) (hW : 1 ≤ W) :
    ladRepOnes n W = ∑ i ∈ Finset.range n, 2 ^ (i * W) := by
  have hbase : 1 < 2 ^ W := by
    have : 2 ^ 1 ≤ 2 ^ W := Nat.pow_le_pow_right (by omega) hW
    omega
  have hmul : (∑ i ∈ Finset.range n, 2 ^ (i * W)) * (2 ^ W - 1) = 2 ^ (n * W) - 1 := by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, add_mul, ih]
      have h1 : 1 ≤ 2 ^ (k * W) := Nat.one_le_pow _ _ (by omega)
      have h2 : 2 ^ ((k + 1) * W) = 2 ^ (k * W) * 2 ^ W := by
        rw [Nat.add_mul, one_mul, pow_add]
      rw [h2]
      zify [h1, (show 1 ≤ 2 ^ W by omega), (show 1 ≤ 2 ^ (k * W) * 2 ^ W by nlinarith)]
      ring
  unfold ladRepOnes
  rw [← hmul, Nat.mul_div_cancel _ (by omega)]

theorem ladRangeMask_eq (lo hi W val : ℕ) (hW : 1 ≤ W) (hlo : lo ≤ hi) :
    ladRangeMask lo hi W val = ∑ i ∈ Finset.Ico lo hi, val * 2 ^ (i * W) := by
  unfold ladRangeMask
  rw [ladRepOnes_eq (hi - lo) W hW, Nat.shiftLeft_eq]
  rw [Finset.sum_mul, Finset.sum_mul]
  have hbij : ∑ x ∈ Finset.range (hi - lo), 2 ^ (x * W) * val * 2 ^ (lo * W) =
      ∑ i ∈ Finset.Ico lo hi, val * 2 ^ (i * W) := by
    refine Finset.sum_bij (fun x _ => lo + x) ?_ ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_range] at hx
      rw [Finset.mem_Ico]
      omega
    · intro x1 _ x2 _ h
      omega
    · intro i hi_mem
      rw [Finset.mem_Ico] at hi_mem
      exact ⟨i - lo, Finset.mem_range.mpr (by omega), by omega⟩
    · intro x _
      rw [Nat.add_mul, pow_add]
      ring
  exact hbij

theorem ladSum_lt (N W : ℕ) (a : ℕ → ℕ) (ha : ∀ i < N, a i < 2 ^ W) :
    ∑ i ∈ Finset.range N, a i * 2 ^ (i * W) < 2 ^ (N * W) := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hprev := ih (fun i hi => ha i (by omega))
    have hak := ha k (by omega)
    have hpow : 2 ^ ((k + 1) * W) = 2 ^ W * 2 ^ (k * W) := by
      rw [Nat.add_mul, one_mul, pow_add, mul_comm]
    rw [hpow]
    have h1 : a k + 1 ≤ 2 ^ W := hak
    have h0 : 0 < 2 ^ (k * W) := Nat.pow_pos (by omega)
    nlinarith

theorem ladSlot_sum_eq (N W : ℕ) (a : ℕ → ℕ) (ha : ∀ i < N, a i < 2 ^ W) :
    ∀ i < N, ladSlot (∑ j ∈ Finset.range N, a j * 2 ^ (j * W)) i W = a i := by
  intro i hi
  unfold ladSlot
  rw [Nat.shiftRight_eq_div_pow]
  have hsplit : ∑ j ∈ Finset.range N, a j * 2 ^ (j * W) =
      (∑ j ∈ Finset.range i, a j * 2 ^ (j * W)) +
      a i * 2 ^ (i * W) +
      (∑ j ∈ Finset.Ico (i + 1) N, a j * 2 ^ (j * W)) := by
    have h1 : Finset.range N = Finset.range (i + 1) ∪ Finset.Ico (i + 1) N := by
      ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range (i + 1)) (Finset.Ico (i + 1) N) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [Finset.mem_range] at hx1
      rw [Finset.mem_Ico] at hx2
      omega
    rw [h1, Finset.sum_union hdisj, Finset.sum_range_succ]
  rw [hsplit]
  have hhi_div : ∃ q, ∑ j ∈ Finset.Ico (i + 1) N, a j * 2 ^ (j * W) = q * (2 ^ W * 2 ^ (i * W)) := by
    refine ⟨∑ j ∈ Finset.Ico (i + 1) N, a j * 2 ^ ((j - (i + 1)) * W), ?_⟩
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro j hj
    rw [Finset.mem_Ico] at hj
    have hexp : j * W = (j - (i + 1)) * W + W + i * W := by
      have : j = (j - (i + 1)) + 1 + i := by omega
      calc j * W = ((j - (i + 1)) + 1 + i) * W := by rw [← this]
        _ = (j - (i + 1)) * W + W + i * W := by ring
    rw [hexp, pow_add, pow_add]
    ring
  rcases hhi_div with ⟨q, hq⟩
  rw [hq]
  have hlo_lt : ∑ j ∈ Finset.range i, a j * 2 ^ (j * W) < 2 ^ (i * W) :=
    ladSum_lt i W a (fun j hj => ha j (by omega))
  have hpos : 0 < 2 ^ (i * W) := Nat.pow_pos (by omega)
  have hrew : (∑ j ∈ Finset.range i, a j * 2 ^ (j * W)) + a i * 2 ^ (i * W) + q * (2 ^ W * 2 ^ (i * W)) =
      (∑ j ∈ Finset.range i, a j * 2 ^ (j * W)) + (a i + q * 2 ^ W) * 2 ^ (i * W) := by ring
  rw [hrew, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hlo_lt, zero_add]
  rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (ha i hi)]

theorem ladVec_eq_sum (N W v : ℕ) (hv : v < 2 ^ (N * W)) :
    v = ∑ i ∈ Finset.range N, ladSlot v i W * 2 ^ (i * W) := by
  induction N generalizing v with
  | zero => simp at hv; simp [hv]
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hpow : 2 ^ ((k + 1) * W) = 2 ^ (k * W) * 2 ^ W := by
      rw [Nat.add_mul, one_mul, pow_add]
    have hdiv_lt : v / 2 ^ (k * W) < 2 ^ W := by
      rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by omega))]
      rw [mul_comm, ← hpow]; exact hv
    have hmod_lt : v % 2 ^ (k * W) < 2 ^ (k * W) := Nat.mod_lt _ (Nat.pow_pos (by omega))
    have hrec := ih (v % 2 ^ (k * W)) hmod_lt
    have hslot_eq : ∀ i ∈ Finset.range k, ladSlot (v % 2 ^ (k * W)) i W = ladSlot v i W := by
      intro i hi
      rw [Finset.mem_range] at hi
      unfold ladSlot
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
      have hfactor : 2 ^ (k * W) = 2 ^ (i * W) * (2 ^ W * 2 ^ ((k - 1 - i) * W)) := by
        have hk : k * W = i * W + W + (k - 1 - i) * W := by
          have : k = i + 1 + (k - 1 - i) := by omega
          calc k * W = (i + 1 + (k - 1 - i)) * W := by rw [← this]
            _ = i * W + W + (k - 1 - i) * W := by ring
        rw [hk, pow_add, pow_add]; ring
      have hrew : v = v % 2 ^ (k * W) + (v / 2 ^ (k * W) * 2 ^ ((k - 1 - i) * W) * 2 ^ W) * 2 ^ (i * W) := by
        have hdm := Nat.div_add_mod v (2 ^ (k * W))
        calc v = v % 2 ^ (k * W) + v / 2 ^ (k * W) * 2 ^ (k * W) := by linarith
          _ = v % 2 ^ (k * W) + v / 2 ^ (k * W) * (2 ^ (i * W) * (2 ^ W * 2 ^ ((k - 1 - i) * W))) := by
              rw [hfactor]
          _ = v % 2 ^ (k * W) + (v / 2 ^ (k * W) * 2 ^ ((k - 1 - i) * W) * 2 ^ W) * 2 ^ (i * W) := by ring
      conv_rhs => rw [hrew]
      rw [Nat.add_mul_div_right _ _ (Nat.pow_pos (by omega)), Nat.add_mul_mod_self_right]
    have hsum_eq : ∑ i ∈ Finset.range k, ladSlot v i W * 2 ^ (i * W) = v % 2 ^ (k * W) := by
      rw [hrec]
      refine Finset.sum_congr rfl ?_
      intro i hi
      rw [hslot_eq i hi]
    rw [hsum_eq]
    have htop : ladSlot v k W = v / 2 ^ (k * W) := by
      unfold ladSlot
      rw [Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hdiv_lt]
    rw [htop]
    have := Nat.div_add_mod v (2 ^ (k * W))
    linarith

theorem ladSlot_testBit (v i W b : ℕ) (hb : b < W) :
    (ladSlot v i W).testBit b = v.testBit (i * W + b) := by
  unfold ladSlot
  rw [Nat.testBit_mod_two_pow, decide_eq_true hb, Bool.true_and, Nat.testBit_shiftRight]

theorem ladRangeMask_testBit (lo hi W val i b : ℕ) (hW : 1 ≤ W) (hlo : lo ≤ hi)
    (hval : val < 2 ^ W) (hi_lo : lo ≤ i) (hi_hi : i < hi) (hb : b < W) :
    (ladRangeMask lo hi W val).testBit (i * W + b) = val.testBit b := by
  rw [ladRangeMask_eq lo hi W val hW hlo]
  let a : ℕ → ℕ := fun j => if lo ≤ j ∧ j < hi then val else 0
  have ha : ∀ j < hi, a j < 2 ^ W := by
    intro j _; dsimp only [a]; split_ifs
    · exact hval
    · exact Nat.pow_pos (by omega)
  have hsum : ∑ j ∈ Finset.Ico lo hi, val * 2 ^ (j * W) = ∑ j ∈ Finset.range hi, a j * 2 ^ (j * W) := by
    have h1 : Finset.range hi = Finset.range lo ∪ Finset.Ico lo hi := by
      ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range lo) (Finset.Ico lo hi) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      rw [Finset.mem_range] at hx1; rw [Finset.mem_Ico] at hx2; omega
    rw [h1, Finset.sum_union hdisj]
    have hzero : ∑ j ∈ Finset.range lo, a j * 2 ^ (j * W) = 0 := by
      refine Finset.sum_eq_zero ?_
      intro j hj; rw [Finset.mem_range] at hj
      dsimp only [a]; simp [show ¬(lo ≤ j ∧ j < hi) by omega]
    rw [hzero, zero_add]
    refine Finset.sum_congr rfl ?_
    intro j hj; rw [Finset.mem_Ico] at hj
    dsimp only [a]; simp [hj]
  rw [hsum, ← ladSlot_testBit _ i W b hb, ladSlot_sum_eq hi W a ha i hi_hi]
  dsimp only [a]; simp [hi_lo, hi_hi]

theorem ladSafeSlots_ok (v N W : ℕ) (hW : 2 ≤ W) (hsafe : ladSafeSlots v N W = true) :
    v < 2 ^ (N * W) ∧ ∀ i < N, 2 ^ (W - 2) ≤ ladSlot v i W ∧ ladSlot v i W < 3 * 2 ^ (W - 2) := by
  unfold ladSafeSlots at hsafe
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hsafe
  rcases hsafe with ⟨hvlt, hmask⟩
  refine ⟨hvlt, ?_⟩
  intro i hi
  have hval_lt : 2 ^ (W - 2) < 2 ^ W := Nat.pow_lt_pow_right (by omega) (by omega)
  have hmbit : (ladRangeMask 0 N W (2 ^ (W - 2))).testBit (i * W + (W - 2)) = true := by
    rw [ladRangeMask_testBit 0 N W (2 ^ (W - 2)) i (W - 2) (by omega) (by omega) hval_lt (by omega) hi (by omega)]
    rw [Nat.testBit_two_pow_self]
  have hland := congrArg (fun x => x.testBit (i * W + (W - 2))) hmask
  rw [Nat.testBit_and, hmbit, Bool.and_true, Nat.testBit_xor, Nat.testBit_shiftRight] at hland
  have hb1 : (ladSlot v i W).testBit (W - 1) = v.testBit (i * W + (W - 2) + 1) := by
    rw [ladSlot_testBit v i W (W - 1) (by omega)]
    congr 1; omega
  have hb0 : (ladSlot v i W).testBit (W - 2) = v.testBit (i * W + (W - 2)) := by
    exact ladSlot_testBit v i W (W - 2) (by omega)
  have hne : (ladSlot v i W).testBit (W - 1) ≠ (ladSlot v i W).testBit (W - 2) := by
    rw [hb1, hb0]
    have hadd : i * W + (W - 2) + 1 = i * W + (W - 2) + 1 := rfl
    have hsh : v.testBit (1 + (i * W + (W - 2))) = v.testBit (i * W + (W - 2) + 1) := by
      congr 1; omega
    rw [hsh] at hland
    cases h1 : v.testBit (i * W + (W - 2) + 1) <;> cases h2 : v.testBit (i * W + (W - 2)) <;>
      simp_all
  have hxlt : ladSlot v i W < 2 ^ W := Nat.mod_lt _ (Nat.pow_pos (by omega))
  set x := ladSlot v i W
  have hpowW : 2 ^ W = 4 * 2 ^ (W - 2) := by
    have : W = (W - 2) + 2 := by omega
    conv_lhs => rw [this, pow_add]
    ring
  have hpowW1 : 2 ^ (W - 1) = 2 * 2 ^ (W - 2) := by
    have : W - 1 = (W - 2) + 1 := by omega
    conv_lhs => rw [this, pow_add]
    ring
  have hq_lt : x / 2 ^ (W - 2) < 4 := by
    rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by omega))]
    linarith
  have hbit0 : x.testBit (W - 2) = decide ((x / 2 ^ (W - 2)) % 2 = 1) :=
    Nat.testBit_eq_decide_div_mod_eq
  have hbit1 : x.testBit (W - 1) = decide (((x / 2 ^ (W - 2)) / 2) % 2 = 1) := by
    rw [Nat.testBit_eq_decide_div_mod_eq, hpowW1, mul_comm, ← Nat.div_div_eq_div_mul]
  have hq_cases : x / 2 ^ (W - 2) = 1 ∨ x / 2 ^ (W - 2) = 2 := by
    rw [hbit1, hbit0] at hne
    generalize hq_def : x / 2 ^ (W - 2) = q at hq_lt hne
    have h4 : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by omega
    rcases h4 with rfl | rfl | rfl | rfl
    · simp at hne
    · left; rfl
    · right; rfl
    · simp at hne
  have hdiv_mod := Nat.div_add_mod x (2 ^ (W - 2))
  have hmod_lt : x % 2 ^ (W - 2) < 2 ^ (W - 2) := Nat.mod_lt _ (Nat.pow_pos (by omega))
  rcases hq_cases with hq1 | hq2
  · rw [hq1] at hdiv_mod; omega
  · rw [hq2] at hdiv_mod; omega

theorem ladShiftAdd_ok (v v' d N W : ℕ) (hW : 2 ≤ W) (hd : d < N) (f : ℕ → ℤ)
    (hv : ladVecOk W N f v) (hsa : ladShiftAdd v d N W = some v') :
    ladVecOk W N (fun i => if d ≤ i then f i + f (i - d) else f i) v' := by
  unfold ladShiftAdd at hsa
  split_ifs at hsa with hsafe
  simp only [Option.some.injEq] at hsa
  have ⟨hvlt, hbounds⟩ := ladSafeSlots_ok v N W hW hsafe
  let a : ℕ → ℕ := fun i => ladSlot v i W
  have ha_lt : ∀ i < N, a i < 2 ^ W := fun i _ => Nat.mod_lt _ (Nat.pow_pos (by omega))
  have hv_sum : v = ∑ i ∈ Finset.range N, a i * 2 ^ (i * W) := ladVec_eq_sum N W v hvlt
  have hmod_sum : v % 2 ^ ((N - d) * W) = ∑ i ∈ Finset.range (N - d), a i * 2 ^ (i * W) := by
    have hsplit : Finset.range N = Finset.range (N - d) ∪ Finset.Ico (N - d) N := by
      ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range (N - d)) (Finset.Ico (N - d) N) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      rw [Finset.mem_range] at hx1; rw [Finset.mem_Ico] at hx2; omega
    rw [hv_sum, hsplit, Finset.sum_union hdisj]
    have hhi : ∃ q, ∑ i ∈ Finset.Ico (N - d) N, a i * 2 ^ (i * W) = q * 2 ^ ((N - d) * W) := by
      refine ⟨∑ i ∈ Finset.Ico (N - d) N, a i * 2 ^ ((i - (N - d)) * W), ?_⟩
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro i hi; rw [Finset.mem_Ico] at hi
      have hexp : i * W = (i - (N - d)) * W + (N - d) * W := by
        have : i = (i - (N - d)) + (N - d) := by omega
        calc i * W = ((i - (N - d)) + (N - d)) * W := by rw [← this]
          _ = (i - (N - d)) * W + (N - d) * W := by ring
      rw [hexp, pow_add]; ring
    rcases hhi with ⟨q, hq⟩
    rw [hq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (ladSum_lt (N - d) W a (fun i hi => ha_lt i (by omega)))]
  have hshifted : (v % 2 ^ ((N - d) * W)) <<< (d * W) =
      ∑ i ∈ Finset.Ico d N, a (i - d) * 2 ^ (i * W) := by
    rw [hmod_sum, Nat.shiftLeft_eq, Finset.sum_mul]
    refine Finset.sum_bij (fun x _ => d + x) ?_ ?_ ?_ ?_
    · intro x hx; rw [Finset.mem_range] at hx; rw [Finset.mem_Ico]; omega
    · intro x1 _ x2 _ h; omega
    · intro i hi; rw [Finset.mem_Ico] at hi
      exact ⟨i - d, Finset.mem_range.mpr (by omega), by omega⟩
    · intro x _
      have hsub : d + x - d = x := by omega
      rw [hsub, Nat.add_mul, pow_add]; ring
  have hbmask : ladRangeMask d N W (2 ^ (W - 1)) =
      ∑ i ∈ Finset.Ico d N, 2 ^ (W - 1) * 2 ^ (i * W) :=
    ladRangeMask_eq d N W (2 ^ (W - 1)) (by omega) (by omega)
  let b : ℕ → ℕ := fun i => if d ≤ i then a i + a (i - d) - 2 ^ (W - 1) else a i
  have hb_lt : ∀ i < N, b i < 2 ^ W := by
    intro i hi
    dsimp only [b]
    split_ifs with hdi
    · have h1 := hbounds i hi
      have h2 := hbounds (i - d) (by omega)
      have hpow1 : 2 ^ (W - 1) = 2 * 2 ^ (W - 2) := by
        have : W - 1 = (W - 2) + 1 := by omega
        conv_lhs => rw [this, pow_add]
        ring
      have hpowW : 2 ^ W = 4 * 2 ^ (W - 2) := by
        have : W = (W - 2) + 2 := by omega
        conv_lhs => rw [this, pow_add]
        ring
      dsimp only [a]
      omega
    · exact ha_lt i hi
  have hv'_sum : v' = ∑ i ∈ Finset.range N, b i * 2 ^ (i * W) := by
    rw [← hsa]
    have hsplit : Finset.range N = Finset.range d ∪ Finset.Ico d N := by
      ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range d) (Finset.Ico d N) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      rw [Finset.mem_range] at hx1; rw [Finset.mem_Ico] at hx2; omega
    have hadd_eq : v + (v % 2 ^ ((N - d) * W)) <<< (d * W) =
        (∑ i ∈ Finset.range N, b i * 2 ^ (i * W)) + ladRangeMask d N W (2 ^ (W - 1)) := by
      rw [hshifted, hv_sum, hbmask, hsplit, Finset.sum_union hdisj, Finset.sum_union hdisj]
      have hlo : ∑ i ∈ Finset.range d, b i * 2 ^ (i * W) = ∑ i ∈ Finset.range d, a i * 2 ^ (i * W) := by
        refine Finset.sum_congr rfl ?_
        intro i hi; rw [Finset.mem_range] at hi; dsimp only [b]; simp [show ¬(d ≤ i) by omega]
      rw [hlo, add_assoc, add_assoc]
      congr 1
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro i hi; rw [Finset.mem_Ico] at hi
      dsimp only [b]; simp only [hi.1, ↓reduceIte]
      have h1 := hbounds i hi.2
      have h2 := hbounds (i - d) (by omega)
      have hpow1 : 2 ^ (W - 1) = 2 * 2 ^ (W - 2) := by
        have : W - 1 = (W - 2) + 1 := by omega
        conv_lhs => rw [this, pow_add]
        ring
      have hge : 2 ^ (W - 1) ≤ a i + a (i - d) := by dsimp only [a]; omega
      have hrew : (a i + a (i - d) - 2 ^ (W - 1)) * 2 ^ (i * W) + 2 ^ (W - 1) * 2 ^ (i * W) =
          (a i + a (i - d) - 2 ^ (W - 1) + 2 ^ (W - 1)) * 2 ^ (i * W) := by ring
      rw [hrew, Nat.sub_add_cancel hge]; ring
    rw [hadd_eq, Nat.add_sub_cancel]
  refine ⟨?_, ?_⟩
  · rw [hv'_sum]; exact ladSum_lt N W b hb_lt
  · intro i hi
    rw [hv'_sum, ladSlot_sum_eq N W b hb_lt i hi]
    dsimp only [b]
    split_ifs with hdi
    · have h1 := hbounds i hi
      have h2 := hbounds (i - d) (by omega)
      have hpow1 : 2 ^ (W - 1) = 2 * 2 ^ (W - 2) := by
        have : W - 1 = (W - 2) + 1 := by omega
        conv_lhs => rw [this, pow_add]
        ring
      have hge : 2 ^ (W - 1) ≤ a i + a (i - d) := by dsimp only [a]; omega
      have hfi := hv.2 i hi
      have hfid := hv.2 (i - d) (by omega)
      zify [hge]
      linarith
    · exact hv.2 i hi

theorem ladDivStepDoubling_ok (fuel : ℕ) :
    ∀ (v v' d N W : ℕ) (hW : 2 ≤ W) (hd : 1 ≤ d) (f : ℕ → ℤ),
    ladVecOk W N f v →
    ladDivStepDoubling v d N W fuel = some v' →
    ladVecOk W N (divStep d f) v' := by
  induction fuel with
  | zero =>
    intro v v' d N W hW hd f hv hrun
    unfold ladDivStepDoubling at hrun
    split_ifs at hrun with hlt
    simp only [Option.some.injEq] at hrun
    subst hrun
    refine ⟨hv.1, ?_⟩
    intro i hi
    rw [divStep, dif_neg (by omega)]
    exact hv.2 i hi
  | succ k ih =>
    intro v v' d N W hW hd f hv hrun
    unfold ladDivStepDoubling at hrun
    split_ifs at hrun with hlt
    · cases hsa : ladShiftAdd v d N W with
      | none => rw [hsa] at hrun; simp at hrun
      | some v1 =>
        rw [hsa] at hrun
        have hv1 := ladShiftAdd_ok v v1 d N W hW hlt f hv hsa
        have hv2 := ih v1 v' (2 * d) N W hW (by omega)
          (fun i => if d ≤ i then f i + f (i - d) else f i) hv1 hrun
        refine ⟨hv2.1, ?_⟩
        intro i hi
        rw [hv2.2 i hi]
        congr 1
        have hstep : divStep (2 * d) (fun n => if d ≤ n then f n + f (n - d) else f n) i = divStep d f i := by
          clear hv hv1 hv2 hrun hsa v v' v1
          induction i using Nat.strongRecOn with
          | ind n ihn =>
            by_cases h1 : n < d
            · rw [divStep, dif_neg (by omega), divStep, dif_neg (by omega), if_neg (by omega)]
            · by_cases h2 : n < 2 * d
              · rw [divStep, dif_neg (by omega), if_pos (by omega)]
                rw [divStep, dif_pos (by omega), divStep, dif_neg (by omega)]
              · have hL : divStep (2 * d) (fun n => if d ≤ n then f n + f (n - d) else f n) n =
                    (if d ≤ n then f n + f (n - d) else f n) +
                    divStep (2 * d) (fun n => if d ≤ n then f n + f (n - d) else f n) (n - 2 * d) := by
                  rw [divStep, dif_pos (by omega)]
                have hR1 : divStep d f n = f n + divStep d f (n - d) := by
                  rw [divStep, dif_pos (by omega)]
                have hR2 : divStep d f (n - d) = f (n - d) + divStep d f (n - d - d) := by
                  rw [divStep, dif_pos (by omega)]
                rw [hL, if_pos (by omega), ihn (n - 2 * d) (by omega) (by omega), hR1, hR2]
                have hsub : n - d - d = n - 2 * d := by omega
                rw [hsub]; ring
        exact hstep
    · simp only [Option.some.injEq] at hrun
      subst hrun
      refine ⟨hv.1, ?_⟩
      intro i hi
      rw [divStep, dif_neg (by omega)]
      exact hv.2 i hi

theorem ladCheckGt_ok (v lo hi N W B : ℕ) (hW : 2 ≤ W) (hlo : lo ≤ hi) (hhi : hi ≤ N)
    (hB : B + 1 ≤ 2 ^ (W - 2)) (f : ℕ → ℤ) (hv : ladVecOk W N f v)
    (hchk : ladCheckGt v lo hi N W B = true) :
    ∀ i, lo ≤ i → i < hi → (B : ℤ) < f i := by
  unfold ladCheckGt at hchk
  split_ifs at hchk with hsafe
  simp only [decide_eq_true_eq, beq_iff_eq] at hchk
  have ⟨hvlt, hbounds⟩ := ladSafeSlots_ok v N W hW hsafe
  let a : ℕ → ℕ := fun i => ladSlot v i W
  let c : ℕ → ℕ := fun i => if lo ≤ i ∧ i < hi then a i - (B + 1) else a i
  have hc_lt : ∀ i < N, c i < 2 ^ W := by
    intro i hiN
    dsimp only [c]
    split_ifs
    · have := Nat.mod_lt (v >>> (i * W)) (Nat.pow_pos (show 0 < 2 by omega) (n := W))
      have : a i < 2 ^ W := this
      omega
    · exact Nat.mod_lt _ (Nat.pow_pos (by omega))
  have hsub_eq : v - ladRangeMask lo hi W (B + 1) = ∑ i ∈ Finset.range N, c i * 2 ^ (i * W) := by
    have hv_sum := ladVec_eq_sum N W v hvlt
    have hmask := ladRangeMask_eq lo hi W (B + 1) (by omega) hlo
    have hadd : (∑ i ∈ Finset.range N, c i * 2 ^ (i * W)) + ladRangeMask lo hi W (B + 1) = v := by
      rw [hv_sum, hmask]
      have h1 : Finset.range N = Finset.range lo ∪ Finset.Ico lo hi ∪ Finset.Ico hi N := by
        ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hd1 : Disjoint (Finset.range lo) (Finset.Ico lo hi) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        rw [Finset.mem_range] at hx1; rw [Finset.mem_Ico] at hx2; omega
      have hd2 : Disjoint (Finset.range lo ∪ Finset.Ico lo hi) (Finset.Ico hi N) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico] at hx1 hx2; omega
      rw [h1, Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_union hd1]
      have hlo_eq : ∑ i ∈ Finset.range lo, c i * 2 ^ (i * W) = ∑ i ∈ Finset.range lo, a i * 2 ^ (i * W) := by
        refine Finset.sum_congr rfl ?_
        intro i hi1; rw [Finset.mem_range] at hi1; dsimp only [c]; simp [show ¬(lo ≤ i ∧ i < hi) by omega]
      have hhi_eq : ∑ i ∈ Finset.Ico hi N, c i * 2 ^ (i * W) = ∑ i ∈ Finset.Ico hi N, a i * 2 ^ (i * W) := by
        refine Finset.sum_congr rfl ?_
        intro i hi1; rw [Finset.mem_Ico] at hi1; dsimp only [c]; simp [show ¬(lo ≤ i ∧ i < hi) by omega]
      have hmid_eq : (∑ i ∈ Finset.Ico lo hi, c i * 2 ^ (i * W)) + ∑ i ∈ Finset.Ico lo hi, (B + 1) * 2 ^ (i * W) =
          ∑ i ∈ Finset.Ico lo hi, a i * 2 ^ (i * W) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl ?_
        intro i hi1; rw [Finset.mem_Ico] at hi1
        dsimp only [c]; simp only [hi1.1, hi1.2, and_self, ↓reduceIte]
        have hge : B + 1 ≤ a i := le_trans hB (hbounds i (by omega)).1
        have hrew : (a i - (B + 1)) * 2 ^ (i * W) + (B + 1) * 2 ^ (i * W) =
            (a i - (B + 1) + (B + 1)) * 2 ^ (i * W) := by ring
        rw [hrew, Nat.sub_add_cancel hge]
      rw [hlo_eq, hhi_eq]; linarith
    rw [← hadd, Nat.add_sub_cancel]
  intro i hli hih
  have hiN : i < N := by omega
  have hval_lt : 2 ^ (W - 1) < 2 ^ W := Nat.pow_lt_pow_right (by omega) (by omega)
  have hmbit : (ladRangeMask lo hi W (2 ^ (W - 1))).testBit (i * W + (W - 1)) = true := by
    rw [ladRangeMask_testBit lo hi W (2 ^ (W - 1)) i (W - 1) (by omega) hlo hval_lt hli hih (by omega)]
    rw [Nat.testBit_two_pow_self]
  have hland := congrArg (fun x => x.testBit (i * W + (W - 1))) hchk
  rw [Nat.testBit_and, hmbit, Bool.and_true] at hland
  have hbit : (c i).testBit (W - 1) = true := by
    rw [← ladSlot_sum_eq N W c hc_lt i hiN, ← hsub_eq, ladSlot_testBit _ i W (W - 1) (by omega)]
    exact hland
  have hci_ge : 2 ^ (W - 1) ≤ c i := by
    rw [Nat.testBit_eq_decide_div_mod_eq] at hbit
    simp only [decide_eq_true_eq] at hbit
    have hpos : 1 ≤ c i / 2 ^ (W - 1) := by
      generalize hq : c i / 2 ^ (W - 1) = q at hbit
      omega
    have hmul : 2 ^ (W - 1) * 1 ≤ 2 ^ (W - 1) * (c i / 2 ^ (W - 1)) := Nat.mul_le_mul_left _ hpos
    have hdm := Nat.div_add_mod (c i) (2 ^ (W - 1))
    omega
  dsimp only [c] at hci_ge
  simp only [hli, hih, and_self, ↓reduceIte] at hci_ge
  have hge : B + 1 ≤ a i := le_trans hB (hbounds i hiN).1
  have hfi := hv.2 i hiN
  have : 2 ^ (W - 1) + B + 1 ≤ a i := by omega
  have : (2 ^ (W - 1) : ℤ) + (B : ℤ) + 1 ≤ (a i : ℤ) := by exact_mod_cast this
  linarith

theorem ladTrunc_ok (v M N W : ℕ) (hM : M ≤ N) (f : ℕ → ℤ) (hv : ladVecOk W N f v) :
    ladVecOk W M f (v % 2 ^ (M * W)) := by
  refine ⟨Nat.mod_lt _ (Nat.pow_pos (by omega)), ?_⟩
  intro i hi
  have hslot : ladSlot (v % 2 ^ (M * W)) i W = ladSlot v i W := by
    unfold ladSlot
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    have hfactor : 2 ^ (M * W) = 2 ^ (i * W) * (2 ^ W * 2 ^ ((M - 1 - i) * W)) := by
      have hm : M * W = i * W + W + (M - 1 - i) * W := by
        have : M = i + 1 + (M - 1 - i) := by omega
        calc M * W = (i + 1 + (M - 1 - i)) * W := by rw [← this]
          _ = i * W + W + (M - 1 - i) * W := by ring
      rw [hm, pow_add, pow_add]; ring
    have hrew : v = v % 2 ^ (M * W) + (v / 2 ^ (M * W) * 2 ^ ((M - 1 - i) * W) * 2 ^ W) * 2 ^ (i * W) := by
      have hdm := Nat.div_add_mod v (2 ^ (M * W))
      calc v = v % 2 ^ (M * W) + v / 2 ^ (M * W) * 2 ^ (M * W) := by linarith
        _ = v % 2 ^ (M * W) + v / 2 ^ (M * W) * (2 ^ (i * W) * (2 ^ W * 2 ^ ((M - 1 - i) * W))) := by
            rw [hfactor]
        _ = v % 2 ^ (M * W) + (v / 2 ^ (M * W) * 2 ^ ((M - 1 - i) * W) * 2 ^ W) * 2 ^ (i * W) := by ring
    conv_rhs => rw [hrew]
    rw [Nat.add_mul_div_right _ _ (Nat.pow_pos (by omega)), Nat.add_mul_mod_self_right]
  rw [hslot]
  exact hv.2 i (by omega)

theorem ladCheckNeZero_ok (count : ℕ) :
    ∀ (v lo N W : ℕ) (f : ℕ → ℤ),
    lo + count ≤ N →
    ladVecOk W N f v →
    ladCheckNeZero v lo count W = true →
    ∀ i, lo ≤ i → i < lo + count → f i ≠ 0 := by
  induction count with
  | zero => intro v lo N W f _ _ _ i h1 h2; omega
  | succ n ih =>
    intro v lo N W f hle hv hchk i h1 h2
    unfold ladCheckNeZero at hchk
    split_ifs at hchk with heq
    by_cases hi : i = lo
    · subst hi
      have hne : ladSlot v i W ≠ 2 ^ (W - 1) := by simpa using heq
      have hfi := hv.2 i (by omega)
      intro hf0
      rw [hf0, zero_add] at hfi
      exact hne (by exact_mod_cast hfi)
    · exact ih v (lo + 1) N W f (by omega) hv hchk i (by omega) (by omega)

theorem ladNegSumParity_ok (count : ℕ) :
    ∀ (v idx N W p acc : ℕ) (f : ℕ → ℤ),
    idx + count ≤ N →
    ladVecOk W N f v →
    (ladNegSumParity v idx count W p acc : ℤ) =
      (acc : ℤ) + ∑ t ∈ (Finset.Ico idx (idx + count)).filter (fun t => t % 2 = p), max 0 (-f t) := by
  induction count with
  | zero =>
    intro v idx N W p acc f _ _
    simp [ladNegSumParity]
  | succ n ih =>
    intro v idx N W p acc f hle hv
    unfold ladNegSumParity
    dsimp only
    rw [ih v (idx + 1) N W p _ f (by omega) hv]
    have hadd : idx + 1 + n = idx + (n + 1) := by omega
    rw [hadd]
    have hico : Finset.Ico idx (idx + (n + 1)) = insert idx (Finset.Ico (idx + 1) (idx + (n + 1))) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hico, Finset.filter_insert]
    have hnotmem : idx ∉ (Finset.Ico (idx + 1) (idx + (n + 1))).filter (fun t => t % 2 = p) := by
      simp
    have hfi := hv.2 idx (by omega)
    by_cases hp : idx % 2 = p
    · simp only [hp, beq_self_eq_true, ↓reduceIte, Finset.sum_insert hnotmem]
      by_cases hlt : ladSlot v idx W < 2 ^ (W - 1)
      · simp only [hlt, ↓reduceIte]
        have hle' : ladSlot v idx W ≤ 2 ^ (W - 1) := le_of_lt hlt
        have hneg : 0 ≤ -f idx := by
          have : (ladSlot v idx W : ℤ) < (2 ^ (W - 1) : ℤ) := by exact_mod_cast hlt
          linarith
        rw [max_eq_right hneg]
        push_cast [hle']
        linarith
      · simp only [hlt, ↓reduceIte]
        have hge : (2 ^ (W - 1) : ℤ) ≤ (ladSlot v idx W : ℤ) := by exact_mod_cast (show 2 ^ (W - 1) ≤ ladSlot v idx W by omega)
        have hnonneg : -f idx ≤ 0 := by linarith
        rw [max_eq_left hnonneg]
        linarith
    · have hbeq : (idx % 2 == p) = false := beq_false_of_ne hp
      simp only [hp, hbeq, ↓reduceIte]
      rfl

theorem ladRunPlain_ok (count : ℕ) :
    ∀ (v v' kStart N W : ℕ), 2 ≤ W → 2 ≤ kStart →
    ladVecOk W N (cSeq (kStart - 1)) v →
    ladRunPlain v kStart count N W = some v' →
    ladVecOk W N (cSeq (kStart - 1 + count)) v' := by
  induction count with
  | zero =>
    intro v v' kStart N W _ _ hv hrun
    simp only [ladRunPlain, Option.some.injEq] at hrun
    subst hrun; simpa using hv
  | succ n ih =>
    intro v v' kStart N W hW hk hv hrun
    unfold ladRunPlain at hrun
    cases hstep : ladDivStepDoubling v (2 * kStart - 1) N W 13 with
    | none => rw [hstep] at hrun; simp at hrun
    | some v1 =>
      rw [hstep] at hrun
      have hv1 := ladDivStepDoubling_ok 13 v v1 (2 * kStart - 1) N W hW (by omega)
        (cSeq (kStart - 1)) hv hstep
      have hc : divStep (2 * kStart - 1) (cSeq (kStart - 1)) = cSeq kStart := by
        funext m
        have h1 : kStart = (kStart - 1) + 1 := by omega
        have h2 : 2 * kStart - 1 = 2 * (kStart - 1) + 1 := by omega
        rw [h2]
        conv_rhs => rw [h1]
        exact (cSeq_succ (kStart - 1) (by omega) m).symm
      rw [hc] at hv1
      have hres := ih v1 v' (kStart + 1) N W hW (by omega) (by simpa using hv1) hrun
      have heq : kStart + 1 - 1 + n = kStart - 1 + (n + 1) := by omega
      rwa [heq] at hres

theorem ladRunPosWin_ok (count : ℕ) :
    ∀ (v v' jStart M N W : ℕ), 2 ≤ W → 1 ≤ jStart →
    M + 9 + (2 * (jStart + count) - 1) ≤ N →
    ladVecOk W N (cSeq jStart) v →
    ladRunPosWin v jStart count M N W = some v' →
    ladVecOk W N (cSeq (jStart + count)) v' ∧
      ∀ j, jStart ≤ j → j < jStart + count →
        ∀ m, M ≤ m → m < M + (2 * j + 1) → 0 < cSeq (j + 1) (m + 9) := by
  induction count with
  | zero =>
    intro v v' jStart M N W _ _ _ hv hrun
    simp only [ladRunPosWin, Option.some.injEq] at hrun
    subst hrun
    exact ⟨by simpa using hv, fun j h1 h2 => by omega⟩
  | succ n ih =>
    intro v v' jStart M N W hW hj hN hv hrun
    unfold ladRunPosWin at hrun
    dsimp only at hrun
    cases hstep : ladDivStepDoubling v (2 * jStart + 1) N W 13 with
    | none => rw [hstep] at hrun; simp at hrun
    | some v1 =>
      rw [hstep] at hrun
      dsimp only at hrun
      split_ifs at hrun with hchk
      have hv1 := ladDivStepDoubling_ok 13 v v1 (2 * jStart + 1) N W hW (by omega)
        (cSeq jStart) hv hstep
      have hcs : divStep (2 * jStart + 1) (cSeq jStart) = cSeq (jStart + 1) := by
        funext m; exact (cSeq_succ jStart hj m).symm
      rw [hcs] at hv1
      have hgt := ladCheckGt_ok v1 (M + 9) (M + 9 + (2 * jStart + 1)) N W 0 hW (by omega) (by omega)
        (by exact Nat.one_le_pow _ _ (by omega)) (cSeq (jStart + 1)) hv1 hchk
      have hrec := ih v1 v' (jStart + 1) M N W hW (by omega) (by omega) hv1 hrun
      have heq : jStart + 1 + n = jStart + (n + 1) := by omega
      rw [heq] at hrec
      refine ⟨hrec.1, ?_⟩
      intro j hj1 hj2 m hm1 hm2
      by_cases hjeq : j = jStart
      · subst hjeq
        have := hgt (m + 9) (by omega) (by omega)
        linarith
      · exact hrec.2 j (by omega) hj2 m hm1 hm2

theorem ladRunMid_ok (count : ℕ) :
    ∀ (v v' kStart lo hi N W : ℕ), 2 ≤ W → 2 ≤ kStart → lo ≤ hi → hi ≤ N →
    ladVecOk W N (cSeq (kStart - 1)) v →
    ladRunMid v kStart count lo hi N W = some v' →
    ladVecOk W N (cSeq (kStart - 1 + count)) v' ∧
      ∀ k, kStart ≤ k → k < kStart + count → ∀ i, lo ≤ i → i < hi → 0 < cSeq k i := by
  induction count with
  | zero =>
    intro v v' kStart lo hi N W _ _ _ _ hv hrun
    simp only [ladRunMid, Option.some.injEq] at hrun
    subst hrun
    exact ⟨by simpa using hv, fun k h1 h2 => by omega⟩
  | succ n ih =>
    intro v v' kStart lo hi N W hW hk hlo hhi hv hrun
    unfold ladRunMid at hrun
    dsimp only at hrun
    cases hstep : ladDivStepDoubling v (2 * kStart - 1) N W 13 with
    | none => rw [hstep] at hrun; simp at hrun
    | some v1 =>
      rw [hstep] at hrun
      dsimp only at hrun
      split_ifs at hrun with hchk
      have hv1 := ladDivStepDoubling_ok 13 v v1 (2 * kStart - 1) N W hW (by omega)
        (cSeq (kStart - 1)) hv hstep
      have hc : divStep (2 * kStart - 1) (cSeq (kStart - 1)) = cSeq kStart := by
        funext m
        have h1 : kStart = (kStart - 1) + 1 := by omega
        have h2 : 2 * kStart - 1 = 2 * (kStart - 1) + 1 := by omega
        rw [h2]
        conv_rhs => rw [h1]
        exact (cSeq_succ (kStart - 1) (by omega) m).symm
      rw [hc] at hv1
      have hgt := ladCheckGt_ok v1 lo hi N W 0 hW hlo hhi
        (by exact Nat.one_le_pow _ _ (by omega)) (cSeq kStart) hv1 hchk
      have hrec := ih v1 v' (kStart + 1) lo hi N W hW (by omega) hlo hhi (by simpa using hv1) hrun
      have heq : kStart + 1 - 1 + n = kStart - 1 + (n + 1) := by omega
      have heq2 : kStart + 1 + n = kStart + (n + 1) := by omega
      rw [heq, heq2] at hrec
      refine ⟨hrec.1, ?_⟩
      intro k hk1 hk2 i hi1 hi2
      by_cases hkeq : k = kStart
      · subst hkeq
        have := hgt i hi1 hi2; linarith
      · exact hrec.2 k (by omega) hk2 i hi1 hi2

theorem ladInitC1_ok (N W : ℕ) (hN : 9 ≤ N) (hW : 10 ≤ W) :
    ladVecOk W N (cSeq 1) (ladInitC1 N W) := by
  have hbias : 70 < 2 ^ (W - 1) := by
    have : 2 ^ 9 ≤ 2 ^ (W - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hpowW : 2 ^ W = 2 * 2 ^ (W - 1) := by
    have : W = (W - 1) + 1 := by omega
    conv_lhs => rw [this, pow_add]
    ring
  let a : ℕ → ℕ := fun i =>
    match i with
    | 0 => 2 ^ (W - 1) + 1
    | 1 => 2 ^ (W - 1) - 8
    | 2 => 2 ^ (W - 1) + 28
    | 3 => 2 ^ (W - 1) - 56
    | 4 => 2 ^ (W - 1) + 70
    | 5 => 2 ^ (W - 1) - 56
    | 6 => 2 ^ (W - 1) + 28
    | 7 => 2 ^ (W - 1) - 8
    | 8 => 2 ^ (W - 1) + 1
    | _ => 2 ^ (W - 1)
  have ha_lt : ∀ i < N, a i < 2 ^ W := by
    intro i _
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> simp only [a] <;> omega
  have hinit_eq : ladInitC1 N W = ∑ i ∈ Finset.range N, a i * 2 ^ (i * W) := by
    unfold ladInitC1
    dsimp only
    rw [ladRangeMask_eq 0 N W (2 ^ (W - 1)) (by omega) (by omega)]
    simp only [Nat.shiftLeft_eq]
    have hsplit : Finset.Ico 0 N = Finset.range 9 ∪ Finset.Ico 9 N := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_range]; omega
    have hsplit2 : Finset.range N = Finset.range 9 ∪ Finset.Ico 9 N := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_range]; omega
    have hdisj : Disjoint (Finset.range 9) (Finset.Ico 9 N) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      rw [Finset.mem_range] at hx1; rw [Finset.mem_Ico] at hx2; omega
    rw [hsplit, hsplit2, Finset.sum_union hdisj, Finset.sum_union hdisj]
    have htail : ∑ i ∈ Finset.Ico 9 N, a i * 2 ^ (i * W) =
        ∑ i ∈ Finset.Ico 9 N, 2 ^ (W - 1) * 2 ^ (i * W) := by
      refine Finset.sum_congr rfl ?_
      intro i hi; rw [Finset.mem_Ico] at hi
      rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | i
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · rfl
    rw [htail]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    dsimp only [a]
    set B := 2 ^ (W - 1)
    set R := ∑ i ∈ Finset.Ico 9 N, B * 2 ^ (i * W)
    have h1 : 8 * 2 ^ (1 * W) ≤ B * 2 ^ (1 * W) := Nat.mul_le_mul_right _ (by omega)
    have h3 : 56 * 2 ^ (3 * W) ≤ B * 2 ^ (3 * W) := Nat.mul_le_mul_right _ (by omega)
    have h5 : 56 * 2 ^ (5 * W) ≤ B * 2 ^ (5 * W) := Nat.mul_le_mul_right _ (by omega)
    have h7 : 8 * 2 ^ (7 * W) ≤ B * 2 ^ (7 * W) := Nat.mul_le_mul_right _ (by omega)
    simp only [zero_mul, pow_zero, mul_one, one_mul]
    have h1' : 8 * 2 ^ W ≤ B * 2 ^ W := by simpa using h1
    have hs1 : 8 * 2 ^ W ≤ B + B * 2 ^ W + B * 2 ^ (2 * W) + B * 2 ^ (3 * W) + B * 2 ^ (4 * W) +
        B * 2 ^ (5 * W) + B * 2 ^ (6 * W) + B * 2 ^ (7 * W) + B * 2 ^ (8 * W) + R + 1 := by omega
    have hs3 : 56 * 2 ^ (3 * W) ≤ B + B * 2 ^ W + B * 2 ^ (2 * W) + B * 2 ^ (3 * W) + B * 2 ^ (4 * W) +
        B * 2 ^ (5 * W) + B * 2 ^ (6 * W) + B * 2 ^ (7 * W) + B * 2 ^ (8 * W) + R + 1 - 8 * 2 ^ W +
        28 * 2 ^ (2 * W) := by omega
    have hs5 : 56 * 2 ^ (5 * W) ≤ B + B * 2 ^ W + B * 2 ^ (2 * W) + B * 2 ^ (3 * W) + B * 2 ^ (4 * W) +
        B * 2 ^ (5 * W) + B * 2 ^ (6 * W) + B * 2 ^ (7 * W) + B * 2 ^ (8 * W) + R + 1 - 8 * 2 ^ W +
        28 * 2 ^ (2 * W) - 56 * 2 ^ (3 * W) + 70 * 2 ^ (4 * W) := by omega
    have hs7 : 8 * 2 ^ (7 * W) ≤ B + B * 2 ^ W + B * 2 ^ (2 * W) + B * 2 ^ (3 * W) + B * 2 ^ (4 * W) +
        B * 2 ^ (5 * W) + B * 2 ^ (6 * W) + B * 2 ^ (7 * W) + B * 2 ^ (8 * W) + R + 1 - 8 * 2 ^ W +
        28 * 2 ^ (2 * W) - 56 * 2 ^ (3 * W) + 70 * 2 ^ (4 * W) - 56 * 2 ^ (5 * W) + 28 * 2 ^ (6 * W) := by omega
    zify [hs1, hs3, hs5, hs7, (show 8 ≤ B by omega), (show 56 ≤ B by omega)]
    ring
  refine ⟨?_, ?_⟩
  · rw [hinit_eq]; exact ladSum_lt N W a ha_lt
  · intro i hi
    rw [hinit_eq, ladSlot_sum_eq N W a ha_lt i hi]
    have hc1 : cSeq 1 i = diffPow 8 delta0 i := rfl
    rw [hc1]
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | i
    · dsimp only [a]; simp [diffPow, diff1, delta0]; ring
    · dsimp only [a]; simp [diffPow, diff1, delta0]; zify [show 8 ≤ 2 ^ (W - 1) by omega]; ring
    · dsimp only [a]; simp [diffPow, diff1, delta0]; ring
    · dsimp only [a]; simp [diffPow, diff1, delta0]; zify [show 56 ≤ 2 ^ (W - 1) by omega]; ring
    · dsimp only [a]; simp [diffPow, diff1, delta0]; ring
    · dsimp only [a]; simp [diffPow, diff1, delta0]; zify [show 56 ≤ 2 ^ (W - 1) by omega]; ring
    · dsimp only [a]; simp [diffPow, diff1, delta0]; ring
    · dsimp only [a]; simp [diffPow, diff1, delta0]; zify [show 8 ≤ 2 ^ (W - 1) by omega]; ring
    · dsimp only [a]; simp [diffPow, diff1, delta0]; ring
    · dsimp only [a]
      have hzero : ∀ r n, r < n → diffPow r delta0 n = 0 := by
        intro r
        induction r with
        | zero => intro n hn; simp [diffPow, delta0, show n ≠ 0 by omega]
        | succ r ihr =>
          intro n hn
          rcases n with _ | m
          · omega
          · simp only [diffPow, diff1, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
            rw [ihr (m + 1) (by omega), ihr m (by omega), sub_zero]
      rw [hzero 8 _ (by omega), zero_add]
      push_cast; rfl

theorem ladCheckAll_sound
    (hc25_pos : ∀ m, 3500 ≤ m → 0 < cSeq 25 (m + 9))
    (hc25_B : ∀ m, 4451 ≤ m → (202121521 : ℤ) < cSeq 25 (m + 9))
    (hchk : ladCheckAll = true) :
    ∀ m, ∀ k, 476 ≤ k → cSeq k (m + 9) ≠ 0 := by
  unfold ladCheckAll at hchk
  dsimp only at hchk
  cases hp : ladRunPlain (ladInitC1 4460 96) 2 24 4460 96 with
  | none => rw [hp] at hchk; simp only [Bool.false_eq_true] at hchk
  | some v25 =>
    rw [hp] at hchk; dsimp only at hchk
    cases hw1 : ladRunPosWin v25 25 15 3500 4460 96 with
    | none => rw [hw1] at hchk; simp only [Bool.false_eq_true] at hchk
    | some v40 =>
      rw [hw1] at hchk; dsimp only at hchk
      by_cases h40a : ladCheckGt v40 1509 3509 4460 96 0 = true
      swap; · simp only [h40a, Bool.not_false, ↓reduceIte, Bool.false_eq_true] at hchk
      by_cases h40b : ladCheckGt v40 1708 4460 4460 96 202121521 = true
      swap; · simp only [h40a, h40b, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hchk
      simp only [h40a, h40b, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
      generalize ht40 : v40 % 2 ^ (2010 * 96) = v40t at hchk
      cases hw2 : ladRunPosWin v40t 40 60 1500 2010 96 with
      | none => rw [hw2] at hchk; simp only [Bool.false_eq_true] at hchk
      | some v100 =>
        rw [hw2] at hchk; dsimp only at hchk
        by_cases h100a : ladCheckGt v100 1059 1509 2010 96 0 = true
        swap; · simp only [h100a, Bool.not_false, ↓reduceIte, Bool.false_eq_true] at hchk
        by_cases h100b : ladCheckGt v100 1080 1708 2010 96 202121521 = true
        swap; · simp only [h100a, h100b, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hchk
        simp only [h100a, h100b, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
        cases hw3 : ladRunPosWin v100 100 376 1050 2010 96 with
        | none => rw [hw3] at hchk; simp only [Bool.false_eq_true] at hchk
        | some v476 =>
          rw [hw3] at hchk; dsimp only at hchk
          by_cases h476a : ladCheckGt v476 951 1074 2010 96 0 = true
          swap; · simp only [h476a, Bool.not_false, ↓reduceIte, Bool.false_eq_true] at hchk
          by_cases h476b : ladCheckGt v476 1074 2010 2010 96 202121521 = true
          swap; · simp only [h476a, h476b, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hchk
          by_cases h476nz : ladCheckNeZero v476 9 942 96 = true
          swap; · simp only [h476a, h476b, h476nz, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hchk
          by_cases h476n0 : ladNegSumParity v476 0 951 96 0 0 ≤ 202121521
          swap; · simp only [h476a, h476b, h476nz, h476n0, decide_false, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hchk
          by_cases h476n1 : ladNegSumParity v476 0 951 96 1 0 ≤ 202121521
          swap; · simp only [h476a, h476b, h476nz, h476n0, h476n1, decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hchk
          simp only [h476a, h476b, h476nz, h476n0, h476n1, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
          generalize ht476 : v476 % 2 ^ (1074 * 96) = v476t at hchk
          cases hmidrun : ladRunMid v476t 477 62 951 1074 1074 96 with
          | none => rw [hmidrun] at hchk; simp only [Bool.false_eq_true] at hchk
          | some v538 =>
            have hv1 := ladInitC1_ok 4460 96 (by omega) (by omega)
            have hv25 := ladRunPlain_ok 24 _ v25 2 4460 96 (by omega) (by omega) hv1 hp
            have ⟨hv40, hwin40⟩ := ladRunPosWin_ok 15 v25 v40 25 3500 4460 96 (by omega) (by omega) (by omega) hv25 hw1
            have hpos_25_40 := cSeq_pos_range 25 40 3500 (by omega) (by omega) hc25_pos hwin40
            have hmono_25_40 := cSeq_mono_range 25 40 3500 (by omega) (by omega)
              (fun j hj1 hj2 => hpos_25_40 (j + 1) (by omega) (by omega))
            have h40_low := ladCheckGt_ok v40 1509 3509 4460 96 0 (by omega) (by omega) (by omega) (by norm_num) (cSeq 40) hv40 h40a
            have h40_pos : ∀ m, 1500 ≤ m → 0 < cSeq 40 (m + 9) := by
              intro m hm
              by_cases hlt : m < 3500
              · have := h40_low (m + 9) (by omega) (by omega); linarith
              · exact hpos_25_40 40 (by omega) le_rfl m (by omega)
            have h40_B_mid := ladCheckGt_ok v40 1708 4460 4460 96 202121521 (by omega) (by omega) (by omega) (by norm_num) (cSeq 40) hv40 h40b
            have h40_B : ∀ m, 1699 ≤ m → (202121521 : ℤ) < cSeq 40 (m + 9) := by
              intro m hm
              by_cases hlt : m < 4451
              · exact h40_B_mid (m + 9) (by omega) (by omega)
              · have hm1 := hc25_B m (by omega)
                have hm2 := hmono_25_40 m (by omega)
                linarith
            have hv40t := ladTrunc_ok v40 2010 4460 96 (by omega) (cSeq 40) hv40
            rw [ht40] at hv40t
            have ⟨hv100, hwin100⟩ := ladRunPosWin_ok 60 _ v100 40 1500 2010 96 (by omega) (by omega) (by omega) hv40t hw2
            have hpos_40_100 := cSeq_pos_range 40 100 1500 (by omega) (by omega) h40_pos hwin100
            have hmono_40_100 := cSeq_mono_range 40 100 1500 (by omega) (by omega)
              (fun j hj1 hj2 => hpos_40_100 (j + 1) (by omega) (by omega))
            have h100_low := ladCheckGt_ok v100 1059 1509 2010 96 0 (by omega) (by omega) (by omega) (by norm_num) (cSeq 100) hv100 h100a
            have h100_pos : ∀ m, 1050 ≤ m → 0 < cSeq 100 (m + 9) := by
              intro m hm
              by_cases hlt : m < 1500
              · have := h100_low (m + 9) (by omega) (by omega); linarith
              · exact hpos_40_100 100 (by omega) le_rfl m (by omega)
            have h100_B_mid := ladCheckGt_ok v100 1080 1708 2010 96 202121521 (by omega) (by omega) (by omega) (by norm_num) (cSeq 100) hv100 h100b
            have h100_B : ∀ m, 1071 ≤ m → (202121521 : ℤ) < cSeq 100 (m + 9) := by
              intro m hm
              by_cases hlt : m < 1699
              · exact h100_B_mid (m + 9) (by omega) (by omega)
              · have hm1 := h40_B m (by omega)
                have hm2 := hmono_40_100 m (by omega)
                linarith
            have ⟨hv476, hwin476⟩ := ladRunPosWin_ok 376 v100 v476 100 1050 2010 96 (by omega) (by omega) (by omega) hv100 hw3
            have hpos_100_476 := cSeq_pos_range 100 476 1050 (by omega) (by omega) h100_pos hwin476
            have hmono_100_476 := cSeq_mono_range 100 476 1050 (by omega) (by omega)
              (fun j hj1 hj2 => hpos_100_476 (j + 1) (by omega) (by omega))
            have h476_B_mid := ladCheckGt_ok v476 1074 2010 2010 96 202121521 (by omega) (by omega) (by omega) (by norm_num) (cSeq 476) hv476 h476b
            have hbeat : ∀ m, 1065 ≤ m → (202121521 : ℤ) < cSeq 476 (m + 9) := by
              intro m hm
              by_cases hlt : m < 2001
              · exact h476_B_mid (m + 9) (by omega) (by omega)
              · have hm1 := h100_B m (by omega)
                have hm2 := hmono_100_476 m (by omega)
                linarith
            have h476_mid := ladCheckGt_ok v476 951 1074 2010 96 0 (by omega) (by omega) (by omega) (by norm_num) (cSeq 476) hv476 h476a
            have hv476t := ladTrunc_ok v476 1074 2010 96 (by omega) (cSeq 476) hv476
            rw [ht476] at hv476t
            have ⟨_, hmid_477⟩ := ladRunMid_ok 62 _ v538 477 951 1074 1074 96 (by omega) (by omega) (by omega) (by omega) hv476t hmidrun
            have hmid : ∀ k, 476 ≤ k → k ≤ 538 → ∀ m, 942 ≤ m → m < 1065 → 0 < cSeq k (m + 9) := by
              intro k hk1 hk2 m hm1 hm2
              by_cases hkeq : k = 476
              · subst hkeq
                have := h476_mid (m + 9) (by omega) (by omega); linarith
              · exact hmid_477 k (by omega) (by omega) (m + 9) (by omega) (by omega)
            have hneg0 : ∑ t ∈ (Finset.range 951).filter (fun t => t % 2 = 0), max 0 (-cSeq 476 t) ≤ (202121521 : ℤ) := by
              have h := ladNegSumParity_ok 951 v476 0 2010 96 0 0 (cSeq 476) (by omega) hv476
              simp only [Nat.cast_zero, zero_add, Nat.Ico_zero_eq_range] at h
              rw [← h]
              exact_mod_cast h476n0
            have hneg1 : ∑ t ∈ (Finset.range 951).filter (fun t => t % 2 = 1), max 0 (-cSeq 476 t) ≤ (202121521 : ℤ) := by
              have h := ladNegSumParity_ok 951 v476 0 2010 96 1 0 (cSeq 476) (by omega) hv476
              simp only [Nat.cast_zero, zero_add, Nat.Ico_zero_eq_range] at h
              rw [← h]
              exact_mod_cast h476n1
            have htail := cSeq_tail_pos_all 202121521 hbeat hmid hneg0 hneg1
            have hnz := ladCheckNeZero_ok 942 v476 9 2010 96 (cSeq 476) (by omega) hv476 h476nz
            intro m k hk
            by_cases hm : 942 ≤ m
            · exact ne_of_gt (htail m hm k hk)
            · have hlt : m + 9 < 2 * 476 + 1 := by omega
              rw [cSeq_eq_of_ge 476 k (by omega) hk (m + 9) hlt]
              exact hnz (m + 9) (by omega) (by omega)
