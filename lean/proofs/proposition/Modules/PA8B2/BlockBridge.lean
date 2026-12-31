import PA8B2.Checker
import PA8B2.LadderCheck
import PA8B2.LadderBridge
import PA8B2.BlockCheck
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

theorem ladCheckGe_ok (v lo hi N W B : ℕ) (hW : 2 ≤ W) (hlo : lo ≤ hi) (hhi : hi ≤ N)
    (hB : B ≤ 2 ^ (W - 2)) (f : ℕ → ℤ) (hv : ladVecOk W N f v)
    (hchk : ladCheckGe v lo hi N W B = true) :
    ∀ i, lo ≤ i → i < hi → (B : ℤ) ≤ f i := by
  unfold ladCheckGe at hchk
  split_ifs at hchk with hsafe
  simp only [decide_eq_true_eq, beq_iff_eq] at hchk
  have ⟨hvlt, hbounds⟩ := ladSafeSlots_ok v N W hW hsafe
  let a : ℕ → ℕ := fun i => ladSlot v i W
  let c : ℕ → ℕ := fun i => if lo ≤ i ∧ i < hi then a i - B else a i
  have hc_lt : ∀ i < N, c i < 2 ^ W := by
    intro i _
    dsimp only [c]; split_ifs
    · have : a i < 2 ^ W := Nat.mod_lt _ (Nat.pow_pos (by omega)); omega
    · exact Nat.mod_lt _ (Nat.pow_pos (by omega))
  have hsub_eq : v - ladRangeMask lo hi W B = ∑ i ∈ Finset.range N, c i * 2 ^ (i * W) := by
    have hv_sum := ladVec_eq_sum N W v hvlt
    have hmask := ladRangeMask_eq lo hi W B (by omega) hlo
    have hadd : (∑ i ∈ Finset.range N, c i * 2 ^ (i * W)) + ladRangeMask lo hi W B = v := by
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
      have hmid_eq : (∑ i ∈ Finset.Ico lo hi, c i * 2 ^ (i * W)) + ∑ i ∈ Finset.Ico lo hi, B * 2 ^ (i * W) =
          ∑ i ∈ Finset.Ico lo hi, a i * 2 ^ (i * W) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl ?_
        intro i hi1; rw [Finset.mem_Ico] at hi1
        dsimp only [c]; simp only [hi1.1, hi1.2, and_self, ↓reduceIte]
        have hge : B ≤ a i := le_trans hB (hbounds i (by omega)).1
        have hrew : (a i - B) * 2 ^ (i * W) + B * 2 ^ (i * W) = (a i - B + B) * 2 ^ (i * W) := by ring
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
      generalize hq : c i / 2 ^ (W - 1) = q at hbit; omega
    have hmul : 2 ^ (W - 1) * 1 ≤ 2 ^ (W - 1) * (c i / 2 ^ (W - 1)) := Nat.mul_le_mul_left _ hpos
    have hdm := Nat.div_add_mod (c i) (2 ^ (W - 1))
    omega
  dsimp only [c] at hci_ge
  simp only [hli, hih, and_self, ↓reduceIte] at hci_ge
  have hge : B ≤ a i := le_trans hB (hbounds i hiN).1
  have hfi := hv.2 i hiN
  have : 2 ^ (W - 1) + B ≤ a i := by omega
  have : (2 ^ (W - 1) : ℤ) + (B : ℤ) ≤ (a i : ℤ) := by exact_mod_cast this
  linarith

theorem ladCheckLe_ok (v lo hi N W B : ℕ) (hW : 2 ≤ W) (hlo : lo ≤ hi) (hhi : hi ≤ N)
    (hB : B + 1 ≤ 2 ^ (W - 2)) (f : ℕ → ℤ) (hv : ladVecOk W N f v)
    (hchk : ladCheckLe v lo hi N W B = true) :
    ∀ i, lo ≤ i → i < hi → f i ≤ (B : ℤ) := by
  unfold ladCheckLe at hchk
  split_ifs at hchk with hsafe
  simp only [decide_eq_true_eq, beq_iff_eq] at hchk
  have ⟨hvlt, hbounds⟩ := ladSafeSlots_ok v N W hW hsafe
  let a : ℕ → ℕ := fun i => ladSlot v i W
  let c : ℕ → ℕ := fun i => if lo ≤ i ∧ i < hi then a i - (B + 1) else a i
  have hc_lt : ∀ i < N, c i < 2 ^ W := by
    intro i _
    dsimp only [c]; split_ifs
    · have : a i < 2 ^ W := Nat.mod_lt _ (Nat.pow_pos (by omega)); omega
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
        have hrew : (a i - (B + 1)) * 2 ^ (i * W) + (B + 1) * 2 ^ (i * W) = (a i - (B + 1) + (B + 1)) * 2 ^ (i * W) := by ring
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
  rw [Nat.testBit_and, hmbit, Bool.and_true, Nat.zero_testBit] at hland
  have hbit : (c i).testBit (W - 1) = false := by
    rw [← ladSlot_sum_eq N W c hc_lt i hiN, ← hsub_eq, ladSlot_testBit _ i W (W - 1) (by omega)]
    exact hland
  have hci_lt : c i < 2 ^ (W - 1) := by
    have hltW : c i < 2 ^ W := hc_lt i hiN
    have hpowW : 2 ^ W = 2 * 2 ^ (W - 1) := by
      have : W = (W - 1) + 1 := by omega
      conv_lhs => rw [this, pow_add]
      ring
    rw [Nat.testBit_eq_decide_div_mod_eq] at hbit
    simp only [decide_eq_false_iff_not] at hbit
    have hq_lt2 : c i / 2 ^ (W - 1) < 2 := by
      rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by omega))]; linarith
    have hq0 : c i / 2 ^ (W - 1) = 0 := by
      generalize hq : c i / 2 ^ (W - 1) = q at hbit hq_lt2; omega
    have hdm := Nat.div_add_mod (c i) (2 ^ (W - 1))
    have hml := Nat.mod_lt (c i) (Nat.pow_pos (show 0 < 2 by omega) (n := W - 1))
    rw [hq0, mul_zero, zero_add] at hdm
    omega
  dsimp only [c] at hci_lt
  simp only [hli, hih, and_self, ↓reduceIte] at hci_lt
  have hge : B + 1 ≤ a i := le_trans hB (hbounds i hiN).1
  have hfi := hv.2 i hiN
  have : a i ≤ 2 ^ (W - 1) + B := by omega
  have : (a i : ℤ) ≤ (2 ^ (W - 1) : ℤ) + (B : ℤ) := by exact_mod_cast this
  linarith

-- Carry invariant: c holds the last d values of g before m0 (or 0 when m0 + j < d)
def carryOk (W d m0 : ℕ) (g : ℕ → ℤ) (c : ℕ) : Prop :=
  ladVecOk W d (fun j => if m0 + j < d then 0 else g (m0 + j - d)) c

def carriesOk (W : ℕ) : List ℕ → (ℕ → ℤ) → ℕ → List (ℕ × ℕ) → Prop
  | [], _, _, cs => cs = []
  | d :: rest, f, m0, cs =>
    ∃ c cs_rest, cs = (d, c) :: cs_rest ∧
      carryOk W d m0 (divStep d f) c ∧
      carriesOk W rest (divStep d f) m0 cs_rest

theorem carriesOk_init (W : ℕ) (hW : 2 ≤ W) (ds : List ℕ) (f : ℕ → ℤ) :
    carriesOk W ds f 0 (ladInitCarries ds W) := by
  induction ds generalizing f with
  | nil => rfl
  | cons d rest ih =>
    refine ⟨ladRangeMask 0 d W (2 ^ (W - 1)), ladInitCarries rest W, rfl, ?_, ih (divStep d f)⟩
    unfold carryOk ladVecOk
    have hmask := ladRangeMask_eq 0 d W (2 ^ (W - 1)) (by omega) (by omega)
    rw [Nat.Ico_zero_eq_range] at hmask
    have ha : ∀ i < d, 2 ^ (W - 1) < 2 ^ W := fun _ _ => Nat.pow_lt_pow_right (by omega) (by omega)
    refine ⟨?_, ?_⟩
    · rw [hmask]; exact ladSum_lt d W (fun _ => 2 ^ (W - 1)) ha
    · intro j hj
      rw [hmask, ladSlot_sum_eq d W (fun _ => 2 ^ (W - 1)) ha j hj]
      simp [hj]

theorem ladBlockDivStep_ok (v c d L W fuel m0 v' c' : ℕ)
    (hW : 2 ≤ W) (hd : 1 ≤ d) (hdL : d ≤ L) (f : ℕ → ℤ)
    (hv : ladVecOk W L (fun i => f (m0 + i)) v)
    (hc : carryOk W d m0 (divStep d f) c)
    (hrun : ladBlockDivStep v c d L W fuel = some (v', c')) :
    ladVecOk W L (fun i => divStep d f (m0 + i)) v' ∧
      carryOk W d (m0 + L) (divStep d f) c' := by
  unfold ladBlockDivStep at hrun
  split_ifs at hrun with hsafe
  simp only [Bool.and_eq_true] at hsafe
  rcases hsafe with ⟨hsafeV, hsafeC⟩
  have ⟨hvlt, hbv⟩ := ladSafeSlots_ok v L W hW hsafeV
  have ⟨hclt, hbc⟩ := ladSafeSlots_ok c d W hW hsafeC
  let a : ℕ → ℕ := fun i => ladSlot v i W
  let ca : ℕ → ℕ := fun i => ladSlot c i W
  let b : ℕ → ℕ := fun i => if i < d then a i + ca i - 2 ^ (W - 1) else a i
  have hpow1 : 2 ^ (W - 1) = 2 * 2 ^ (W - 2) := by
    have : W - 1 = (W - 2) + 1 := by omega
    conv_lhs => rw [this, pow_add]
    ring
  have hpowW : 2 ^ W = 4 * 2 ^ (W - 2) := by
    have : W = (W - 2) + 2 := by omega
    conv_lhs => rw [this, pow_add]
    ring
  have hb_lt : ∀ i < L, b i < 2 ^ W := by
    intro i hi
    dsimp only [b]
    split_ifs with hid
    · have h1 := hbv i hi
      have h2 := hbc i hid
      dsimp only [a, ca]; omega
    · exact Nat.mod_lt _ (Nat.pow_pos (by omega))
  have hv0_eq : v + c - ladRangeMask 0 d W (2 ^ (W - 1)) = ∑ i ∈ Finset.range L, b i * 2 ^ (i * W) := by
    have hv_sum := ladVec_eq_sum L W v hvlt
    have hc_sum := ladVec_eq_sum d W c hclt
    have hmask := ladRangeMask_eq 0 d W (2 ^ (W - 1)) (by omega) (by omega)
    rw [Nat.Ico_zero_eq_range] at hmask
    have hadd : (∑ i ∈ Finset.range L, b i * 2 ^ (i * W)) + ladRangeMask 0 d W (2 ^ (W - 1)) = v + c := by
      rw [hv_sum, hc_sum, hmask]
      have hsplit : Finset.range L = Finset.range d ∪ Finset.Ico d L := by
        ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range d) (Finset.Ico d L) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        rw [Finset.mem_range] at hx1; rw [Finset.mem_Ico] at hx2; omega
      rw [hsplit, Finset.sum_union hdisj, Finset.sum_union hdisj]
      have hhi : ∑ i ∈ Finset.Ico d L, b i * 2 ^ (i * W) = ∑ i ∈ Finset.Ico d L, a i * 2 ^ (i * W) := by
        refine Finset.sum_congr rfl ?_
        intro i hi; rw [Finset.mem_Ico] at hi; dsimp only [b]; simp [show ¬(i < d) by omega]
      have hlo : (∑ i ∈ Finset.range d, b i * 2 ^ (i * W)) + ∑ i ∈ Finset.range d, 2 ^ (W - 1) * 2 ^ (i * W) =
          (∑ i ∈ Finset.range d, a i * 2 ^ (i * W)) + ∑ i ∈ Finset.range d, ca i * 2 ^ (i * W) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl ?_
        intro i hi; rw [Finset.mem_range] at hi
        dsimp only [b]; simp only [hi, ↓reduceIte]
        have h1 := hbv i (by omega)
        have h2 := hbc i hi
        have hge : 2 ^ (W - 1) ≤ a i + ca i := by dsimp only [a, ca]; omega
        have hrew : (a i + ca i - 2 ^ (W - 1)) * 2 ^ (i * W) + 2 ^ (W - 1) * 2 ^ (i * W) =
            (a i + ca i - 2 ^ (W - 1) + 2 ^ (W - 1)) * 2 ^ (i * W) := by ring
        rw [hrew, Nat.sub_add_cancel hge]; ring
      rw [hhi]; linarith
    rw [← hadd, Nat.add_sub_cancel]
  let fc : ℕ → ℤ := fun i => f (m0 + i) + if i < d then (if m0 + i < d then 0 else divStep d f (m0 + i - d)) else 0
  have hv0_ok : ladVecOk W L fc (v + c - ladRangeMask 0 d W (2 ^ (W - 1))) := by
    refine ⟨by rw [hv0_eq]; exact ladSum_lt L W b hb_lt, ?_⟩
    intro i hi
    rw [hv0_eq, ladSlot_sum_eq L W b hb_lt i hi]
    dsimp only [b, fc]
    by_cases hid : i < d
    · simp only [hid, ↓reduceIte]
      have h1 := hbv i hi
      have h2 := hbc i hid
      have hge : 2 ^ (W - 1) ≤ a i + ca i := by dsimp only [a, ca]; omega
      have hfi := hv.2 i hi
      have hci := hc.2 i hid
      dsimp only at hfi hci
      by_cases hm : m0 + i < d
      · simp only [hm, ↓reduceIte] at hci ⊢
        zify [hge]; dsimp only [a, ca]; linarith
      · simp only [hm, ↓reduceIte] at hci ⊢
        zify [hge]; dsimp only [a, ca]; linarith
    · simp only [hid, ↓reduceIte, add_zero]; exact hv.2 i hi
  cases hstep : ladDivStepDoubling (v + c - ladRangeMask 0 d W (2 ^ (W - 1))) d L W fuel with
  | none => rw [hstep] at hrun; simp at hrun
  | some v1 =>
    rw [hstep] at hrun
    simp only [Option.some.injEq, Prod.mk.injEq] at hrun
    rcases hrun with ⟨rfl, rfl⟩
    have hv1 := ladDivStepDoubling_ok fuel _ v1 d L W hW hd fc hv0_ok hstep
    have hdiv_eq : ∀ i < L, divStep d fc i = divStep d f (m0 + i) := by
      intro i hi
      induction i using Nat.strongRecOn with
      | ind i ihi =>
        by_cases hid : i < d
        · rw [divStep, dif_neg (by omega)]
          dsimp only [fc]
          rw [if_pos hid]
          by_cases hm : m0 + i < d
          · rw [if_pos hm, add_zero, divStep, dif_neg (by omega)]
          · rw [if_neg hm]
            have hR : divStep d f (m0 + i) = f (m0 + i) + divStep d f (m0 + i - d) := by
              rw [divStep, dif_pos (by omega)]
            rw [hR]
        · rw [divStep, dif_pos (by omega)]
          dsimp only [fc]; rw [if_neg hid, add_zero]
          rw [ihi (i - d) (by omega) (by omega)]
          have hR : divStep d f (m0 + i) = f (m0 + i) + divStep d f (m0 + i - d) := by
            rw [divStep, dif_pos (by omega)]
          rw [hR]
          have hsub : m0 + i - d = m0 + (i - d) := by omega
          rw [hsub]
    have hv1_ok : ladVecOk W L (fun i => divStep d f (m0 + i)) v1 := by
      refine ⟨hv1.1, ?_⟩
      intro i hi
      rw [hv1.2 i hi, hdiv_eq i hi]
    refine ⟨hv1_ok, ?_⟩
    unfold carryOk ladVecOk
    refine ⟨?_, ?_⟩
    · rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.pow_pos (by omega))]
      have hexp : d * W + (L - d) * W = L * W := by
        have : d + (L - d) = L := by omega
        calc d * W + (L - d) * W = (d + (L - d)) * W := by ring
          _ = L * W := by rw [this]
      rw [← pow_add, hexp]; exact hv1_ok.1
    · intro j hj
      have hslot : ladSlot (v1 >>> ((L - d) * W)) j W = ladSlot v1 (L - d + j) W := by
        unfold ladSlot
        rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
        rw [Nat.div_div_eq_div_mul, ← pow_add, ← Nat.add_mul]
      rw [hslot, hv1_ok.2 (L - d + j) (by omega)]
      have hnotlt : ¬(m0 + L + j < d) := by omega
      dsimp only
      rw [if_neg hnotlt]
      have hidx : m0 + L + j - d = m0 + (L - d + j) := by omega
      rw [hidx]

theorem ladBlockDivSteps_ok (ds : List ℕ) :
    ∀ (v v' L W fuel m0 : ℕ) (cs cs' : List (ℕ × ℕ)) (f : ℕ → ℤ),
    2 ≤ W → (∀ d ∈ ds, 1 ≤ d ∧ d ≤ L) →
    ladVecOk W L (fun i => f (m0 + i)) v →
    carriesOk W ds f m0 cs →
    ladBlockDivSteps v cs L W fuel = some (v', cs') →
    ladVecOk W L (fun i => divSteps ds f (m0 + i)) v' ∧
      carriesOk W ds (f) (m0 + L) cs' := by
  induction ds with
  | nil =>
    intro v v' L W fuel m0 cs cs' f _ _ hv hc hrun
    rw [hc] at hrun
    simp only [ladBlockDivSteps, Option.some.injEq, Prod.mk.injEq] at hrun
    rcases hrun with ⟨rfl, rfl⟩
    exact ⟨hv, rfl⟩
  | cons d rest ih =>
    intro v v' L W fuel m0 cs cs' f hW hds hv hc hrun
    rcases hc with ⟨c, cs_rest, rfl, hc0, hcrest⟩
    unfold ladBlockDivSteps at hrun
    cases hs1 : ladBlockDivStep v c d L W fuel with
    | none => rw [hs1] at hrun; simp at hrun
    | some p1 =>
      rcases p1 with ⟨v1, c1⟩
      rw [hs1] at hrun
      dsimp only at hrun
      cases hs2 : ladBlockDivSteps v1 cs_rest L W fuel with
      | none => rw [hs2] at hrun; simp at hrun
      | some p2 =>
        rcases p2 with ⟨v2, rest2⟩
        rw [hs2] at hrun
        simp only [Option.some.injEq, Prod.mk.injEq] at hrun
        rcases hrun with ⟨rfl, rfl⟩
        have hd := hds d (List.mem_cons_self ..)
        have ⟨hv1, hc1⟩ := ladBlockDivStep_ok v c d L W fuel m0 v1 c1 hW hd.1 hd.2 f hv hc0 hs1
        have ⟨hv2, hcrest2⟩ := ih v1 v2 L W fuel m0 cs_rest rest2 (divStep d f) hW
          (fun x hx => hds x (List.mem_cons_of_mem d hx)) hv1 hcrest hs2
        exact ⟨hv2, ⟨c1, rest2, rfl, hc1, hcrest2⟩⟩

-- Init block lemmas for diffPow 1, 2, 4, 8
theorem diffPow_delta0_zero_of_gt (r n : ℕ) (hn : r < n) : diffPow r delta0 n = 0 := by
  induction r generalizing n with
  | zero => simp [diffPow, delta0, show n ≠ 0 by omega]
  | succ r ih =>
    rcases n with _ | m
    · omega
    · simp only [diffPow, diff1, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      rw [ih (m + 1) (by omega), ih m (by omega), sub_zero]

theorem ladRangeMask_zero_ok (L W : ℕ) (hW : 2 ≤ W) (f : ℕ → ℤ) (hf : ∀ i < L, f i = 0) :
    ladVecOk W L f (ladRangeMask 0 L W (2 ^ (W - 1))) := by
  have hmask := ladRangeMask_eq 0 L W (2 ^ (W - 1)) (by omega) (by omega)
  rw [Nat.Ico_zero_eq_range] at hmask
  have ha : ∀ i < L, 2 ^ (W - 1) < 2 ^ W := fun _ _ => Nat.pow_lt_pow_right (by omega) (by omega)
  refine ⟨by rw [hmask]; exact ladSum_lt L W (fun _ => 2 ^ (W - 1)) ha, ?_⟩
  intro i hi
  rw [hmask, ladSlot_sum_eq L W (fun _ => 2 ^ (W - 1)) ha i hi, hf i hi, zero_add]
  push_cast; rfl

theorem ladBlockInitDiff1_ok (m0 L W : ℕ) (hL : 2 ≤ L) (hW : 4 ≤ W) (hm0 : m0 = 0 ∨ 2 ≤ m0) :
    ladVecOk W L (fun i => diffPow 1 delta0 (m0 + i)) (ladBlockInitDiff1 m0 L W) := by
  unfold ladBlockInitDiff1
  rcases hm0 with rfl | hge
  · simp only [beq_self_eq_true, ↓reduceIte, zero_add]
    have hbias : 1 < 2 ^ (W - 1) := by
      have : 2 ^ 3 ≤ 2 ^ (W - 1) := Nat.pow_le_pow_right (by omega) (by omega); omega
    have hpowW : 2 ^ W = 2 * 2 ^ (W - 1) := by
      have : W = (W - 1) + 1 := by omega
      conv_lhs => rw [this, pow_add]
      ring
    let a : ℕ → ℕ := fun i => match i with | 0 => 2 ^ (W - 1) + 1 | 1 => 2 ^ (W - 1) - 1 | _ => 2 ^ (W - 1)
    have ha : ∀ i < L, a i < 2 ^ W := by
      intro i _; rcases i with _ | _ | i <;> simp only [a] <;> omega
    have heq : ladRangeMask 0 L W (2 ^ (W - 1)) + 1 - (1 <<< W) = ∑ i ∈ Finset.range L, a i * 2 ^ (i * W) := by
      rw [ladRangeMask_eq 0 L W (2 ^ (W - 1)) (by omega) (by omega), Nat.shiftLeft_eq]
      have hs1 : Finset.Ico 0 L = Finset.range 2 ∪ Finset.Ico 2 L := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_range]; omega
      have hs2 : Finset.range L = Finset.range 2 ∪ Finset.Ico 2 L := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_range]; omega
      have hd : Disjoint (Finset.range 2) (Finset.Ico 2 L) := by
        rw [Finset.disjoint_left]; intro x h1 h2; rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega
      rw [hs1, hs2, Finset.sum_union hd, Finset.sum_union hd]
      have ht : ∑ i ∈ Finset.Ico 2 L, a i * 2 ^ (i * W) = ∑ i ∈ Finset.Ico 2 L, 2 ^ (W - 1) * 2 ^ (i * W) := by
        refine Finset.sum_congr rfl (fun i hi => ?_)
        rw [Finset.mem_Ico] at hi
        rcases i with _ | _ | i
        · omega
        · omega
        · rfl
      rw [ht]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, zero_mul, pow_zero, mul_one, one_mul, a]
      set B := 2 ^ (W - 1)
      have h1 : 2 ^ W ≤ B * 2 ^ W := Nat.le_mul_of_pos_left _ (by omega)
      zify [(show 2 ^ W ≤ B + B * 2 ^ W + ∑ i ∈ Finset.Ico 2 L, B * 2 ^ (i * W) + 1 by omega), (show 1 ≤ B by omega)]
      ring
    refine ⟨by rw [heq]; exact ladSum_lt L W a ha, ?_⟩
    intro i hi
    rw [heq, ladSlot_sum_eq L W a ha i hi]
    rcases i with _ | _ | i
    · simp [a, diffPow, diff1, delta0]; ring
    · dsimp only [a]; simp only [diffPow, diff1, delta0, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.sub_self]; zify [show 1 ≤ 2 ^ (W - 1) by omega]; ring
    · dsimp only; rw [diffPow_delta0_zero_of_gt 1 _ (by omega), zero_add]; push_cast; rfl
  · have hbeq : (m0 == 0) = false := beq_false_of_ne (by omega)
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    exact ladRangeMask_zero_ok L W (by omega) _ (fun i _ => diffPow_delta0_zero_of_gt 1 (m0 + i) (by omega))

theorem ladBlockInitDiff2_ok (m0 L W : ℕ) (hL : 3 ≤ L) (hW : 4 ≤ W) (hm0 : m0 = 0 ∨ 3 ≤ m0) :
    ladVecOk W L (fun i => diffPow 2 delta0 (m0 + i)) (ladBlockInitDiff2 m0 L W) := by
  unfold ladBlockInitDiff2
  rcases hm0 with rfl | hge
  · simp only [beq_self_eq_true, ↓reduceIte, zero_add]
    have hbias : 2 < 2 ^ (W - 1) := by
      have : 2 ^ 3 ≤ 2 ^ (W - 1) := Nat.pow_le_pow_right (by omega) (by omega); omega
    have hpowW : 2 ^ W = 2 * 2 ^ (W - 1) := by
      have : W = (W - 1) + 1 := by omega
      conv_lhs => rw [this, pow_add]
      ring
    let a : ℕ → ℕ := fun i => match i with | 0 => 2 ^ (W - 1) + 1 | 1 => 2 ^ (W - 1) - 2 | 2 => 2 ^ (W - 1) + 1 | _ => 2 ^ (W - 1)
    have ha : ∀ i < L, a i < 2 ^ W := by
      intro i _; rcases i with _ | _ | _ | i <;> simp only [a] <;> omega
    have heq : ladRangeMask 0 L W (2 ^ (W - 1)) + 1 - (2 <<< W) + (1 <<< (2 * W)) = ∑ i ∈ Finset.range L, a i * 2 ^ (i * W) := by
      rw [ladRangeMask_eq 0 L W (2 ^ (W - 1)) (by omega) (by omega), Nat.shiftLeft_eq, Nat.shiftLeft_eq]
      have hs1 : Finset.Ico 0 L = Finset.range 3 ∪ Finset.Ico 3 L := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_range]; omega
      have hs2 : Finset.range L = Finset.range 3 ∪ Finset.Ico 3 L := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_range]; omega
      have hd : Disjoint (Finset.range 3) (Finset.Ico 3 L) := by
        rw [Finset.disjoint_left]; intro x h1 h2; rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega
      rw [hs1, hs2, Finset.sum_union hd, Finset.sum_union hd]
      have ht : ∑ i ∈ Finset.Ico 3 L, a i * 2 ^ (i * W) = ∑ i ∈ Finset.Ico 3 L, 2 ^ (W - 1) * 2 ^ (i * W) := by
        refine Finset.sum_congr rfl (fun i hi => ?_)
        rw [Finset.mem_Ico] at hi
        rcases i with _ | _ | _ | i
        · omega
        · omega
        · omega
        · rfl
      rw [ht]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, zero_mul, pow_zero, mul_one, one_mul, a]
      set B := 2 ^ (W - 1)
      have h1 : 2 * 2 ^ W ≤ B * 2 ^ W := Nat.mul_le_mul_right _ (by omega)
      zify [(show 2 * 2 ^ W ≤ B + B * 2 ^ W + B * 2 ^ (2 * W) + ∑ i ∈ Finset.Ico 3 L, B * 2 ^ (i * W) + 1 by omega), (show 2 ≤ B by omega)]
      ring
    refine ⟨by rw [heq]; exact ladSum_lt L W a ha, ?_⟩
    intro i hi
    rw [heq, ladSlot_sum_eq L W a ha i hi]
    rcases i with _ | _ | _ | i
    · simp [a, diffPow, diff1, delta0]; ring
    · simp [a, diffPow, diff1, delta0]; zify [show 2 ≤ 2 ^ (W - 1) by omega]; ring
    · simp [a, diffPow, diff1, delta0]; ring
    · dsimp only; rw [diffPow_delta0_zero_of_gt 2 _ (by omega), zero_add]; push_cast; rfl
  · have hbeq : (m0 == 0) = false := beq_false_of_ne (by omega)
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    exact ladRangeMask_zero_ok L W (by omega) _ (fun i _ => diffPow_delta0_zero_of_gt 2 (m0 + i) (by omega))

theorem ladBlockInitDiff4_ok (m0 L W : ℕ) (hL : 5 ≤ L) (hW : 5 ≤ W) (hm0 : m0 = 0 ∨ 5 ≤ m0) :
    ladVecOk W L (fun i => diffPow 4 delta0 (m0 + i)) (ladBlockInitDiff4 m0 L W) := by
  unfold ladBlockInitDiff4
  rcases hm0 with rfl | hge
  · simp only [beq_self_eq_true, ↓reduceIte, zero_add]
    have hbias : 6 < 2 ^ (W - 1) := by
      have : 2 ^ 4 ≤ 2 ^ (W - 1) := Nat.pow_le_pow_right (by omega) (by omega); omega
    have hpowW : 2 ^ W = 2 * 2 ^ (W - 1) := by
      have : W = (W - 1) + 1 := by omega
      conv_lhs => rw [this, pow_add]
      ring
    let a : ℕ → ℕ := fun i => match i with
      | 0 => 2 ^ (W - 1) + 1 | 1 => 2 ^ (W - 1) - 4 | 2 => 2 ^ (W - 1) + 6
      | 3 => 2 ^ (W - 1) - 4 | 4 => 2 ^ (W - 1) + 1 | _ => 2 ^ (W - 1)
    have ha : ∀ i < L, a i < 2 ^ W := by
      intro i _; rcases i with _ | _ | _ | _ | _ | i <;> simp only [a] <;> omega
    have heq : ladRangeMask 0 L W (2 ^ (W - 1)) + 1 - (4 <<< W) + (6 <<< (2 * W)) - (4 <<< (3 * W)) + (1 <<< (4 * W)) =
        ∑ i ∈ Finset.range L, a i * 2 ^ (i * W) := by
      rw [ladRangeMask_eq 0 L W (2 ^ (W - 1)) (by omega) (by omega)]
      simp only [Nat.shiftLeft_eq]
      have hs1 : Finset.Ico 0 L = Finset.range 5 ∪ Finset.Ico 5 L := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_range]; omega
      have hs2 : Finset.range L = Finset.range 5 ∪ Finset.Ico 5 L := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_range]; omega
      have hd : Disjoint (Finset.range 5) (Finset.Ico 5 L) := by
        rw [Finset.disjoint_left]; intro x h1 h2; rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega
      rw [hs1, hs2, Finset.sum_union hd, Finset.sum_union hd]
      have ht : ∑ i ∈ Finset.Ico 5 L, a i * 2 ^ (i * W) = ∑ i ∈ Finset.Ico 5 L, 2 ^ (W - 1) * 2 ^ (i * W) := by
        refine Finset.sum_congr rfl (fun i hi => ?_)
        rw [Finset.mem_Ico] at hi
        rcases i with _ | _ | _ | _ | _ | i
        · omega
        · omega
        · omega
        · omega
        · omega
        · rfl
      rw [ht]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, zero_mul, pow_zero, mul_one, one_mul, a]
      set B := 2 ^ (W - 1)
      have h1 : 4 * 2 ^ W ≤ B * 2 ^ W := Nat.mul_le_mul_right _ (by omega)
      have h3 : 4 * 2 ^ (3 * W) ≤ B * 2 ^ (3 * W) := Nat.mul_le_mul_right _ (by omega)
      set R := ∑ i ∈ Finset.Ico 5 L, B * 2 ^ (i * W)
      have hs1' : 4 * 2 ^ W ≤ B + B * 2 ^ W + B * 2 ^ (2 * W) + B * 2 ^ (3 * W) + B * 2 ^ (4 * W) + R + 1 := by omega
      have hs3' : 4 * 2 ^ (3 * W) ≤ B + B * 2 ^ W + B * 2 ^ (2 * W) + B * 2 ^ (3 * W) + B * 2 ^ (4 * W) + R + 1 - 4 * 2 ^ W + 6 * 2 ^ (2 * W) := by omega
      zify [hs1', hs3', (show 4 ≤ B by omega)]
      ring
    refine ⟨by rw [heq]; exact ladSum_lt L W a ha, ?_⟩
    intro i hi
    rw [heq, ladSlot_sum_eq L W a ha i hi]
    rcases i with _ | _ | _ | _ | _ | i
    · simp [a, diffPow, diff1, delta0]; ring
    · simp [a, diffPow, diff1, delta0]; zify [show 4 ≤ 2 ^ (W - 1) by omega]; ring
    · simp [a, diffPow, diff1, delta0]; ring
    · simp [a, diffPow, diff1, delta0]; zify [show 4 ≤ 2 ^ (W - 1) by omega]; ring
    · simp [a, diffPow, diff1, delta0]; ring
    · dsimp only; rw [diffPow_delta0_zero_of_gt 4 _ (by omega), zero_add]; push_cast; rfl
  · have hbeq : (m0 == 0) = false := beq_false_of_ne (by omega)
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    exact ladRangeMask_zero_ok L W (by omega) _ (fun i _ => diffPow_delta0_zero_of_gt 4 (m0 + i) (by omega))

theorem ladBlockInitDiff8_ok (m0 L W : ℕ) (hL : 9 ≤ L) (hW : 10 ≤ W) (hm0 : m0 = 0 ∨ 9 ≤ m0) :
    ladVecOk W L (fun i => diffPow 8 delta0 (m0 + i)) (ladBlockInitDiff8 m0 L W) := by
  unfold ladBlockInitDiff8
  rcases hm0 with rfl | hge
  · simp only [beq_self_eq_true, ↓reduceIte, zero_add]
    exact ladInitC1_ok L W hL hW
  · have hbeq : (m0 == 0) = false := beq_false_of_ne (by omega)
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    exact ladRangeMask_zero_ok L W (by omega) _ (fun i _ => diffPow_delta0_zero_of_gt 8 (m0 + i) (by omega))

-- Fast negative sum soundness
theorem ladNegSumSmall_ok (count : ℕ) :
    ∀ (v baseIdx L W acc : ℕ) (f : ℕ → ℤ),
    baseIdx + count ≤ L →
    (∀ j < count, (ladSlot v j W : ℤ) = f (baseIdx + j) + (2 ^ (W - 1) : ℤ)) →
    (ladNegSumSmall v count W (2 ^ (W - 1)) acc : ℤ) =
      (acc : ℤ) + ∑ j ∈ Finset.range count, max 0 (-f (baseIdx + j)) := by
  induction count with
  | zero => intro v baseIdx L W acc f _ _; simp [ladNegSumSmall]
  | succ n ih =>
    intro v baseIdx L W acc f hle hv
    unfold ladNegSumSmall
    dsimp only
    have hshift : ∀ j < n, (ladSlot (v >>> W) j W : ℤ) = f (baseIdx + 1 + j) + (2 ^ (W - 1) : ℤ) := by
      intro j hj
      have hs : ladSlot (v >>> W) j W = ladSlot v (j + 1) W := by
        unfold ladSlot
        rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
        rw [Nat.div_div_eq_div_mul, ← pow_add]
        congr 2; ring
      rw [hs, hv (j + 1) (by omega)]
      congr 2; omega
    rw [ih (v >>> W) (baseIdx + 1) L W _ f (by omega) hshift]
    have h0 := hv 0 (by omega)
    have hs0 : ladSlot v 0 W = v % 2 ^ W := by unfold ladSlot; rw [Nat.shiftRight_eq_div_pow, zero_mul, pow_zero, Nat.div_one]
    rw [hs0, Nat.add_zero] at h0
    have hsplit : ∑ j ∈ Finset.range (n + 1), max 0 (-f (baseIdx + j)) =
        max 0 (-f baseIdx) + ∑ j ∈ Finset.range n, max 0 (-f (baseIdx + 1 + j)) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.add_zero]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl (fun x _ => ?_)
      congr 3; omega
    rw [hsplit]
    by_cases hlt : v % 2 ^ W < 2 ^ (W - 1)
    · simp only [hlt, ↓reduceIte]
      have hneg : 0 ≤ -f baseIdx := by
        have : ((v % 2 ^ W : ℕ) : ℤ) < (2 ^ (W - 1) : ℤ) := by exact_mod_cast hlt
        linarith
      rw [max_eq_right hneg]
      have hle' : v % 2 ^ W ≤ 2 ^ (W - 1) := le_of_lt hlt
      have hcast : ((acc + (2 ^ (W - 1) - v % 2 ^ W) : ℕ) : ℤ) = (acc : ℤ) + ((2 ^ (W - 1) : ℤ) - ((v % 2 ^ W : ℕ) : ℤ)) := by
        rw [Nat.cast_add, Nat.cast_sub hle', Nat.cast_pow, Nat.cast_ofNat]
      rw [hcast]; linarith
    · simp only [hlt, ↓reduceIte]
      have hnn : -f baseIdx ≤ 0 := by
        have : (2 ^ (W - 1) : ℤ) ≤ ((v % 2 ^ W : ℕ) : ℤ) := by exact_mod_cast (show 2 ^ (W - 1) ≤ v % 2 ^ W by omega)
        linarith
      rw [max_eq_left hnn]; linarith

theorem ladNegSumFastGo_ok (rem : ℕ) :
    ∀ (cur baseIdx L W acc : ℕ) (f : ℕ → ℤ),
    baseIdx + rem ≤ L →
    (∀ j < rem, (ladSlot cur j W : ℤ) = f (baseIdx + j) + (2 ^ (W - 1) : ℤ)) →
    (ladNegSumFastGo cur rem W (2 ^ (W - 1)) acc : ℤ) =
      (acc : ℤ) + ∑ j ∈ Finset.range rem, max 0 (-f (baseIdx + j)) := by
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro cur baseIdx L W acc f hle hv
    unfold ladNegSumFastGo
    by_cases h0 : rem = 0
    · subst h0; simp only [beq_self_eq_true, ↓reduceIte, Finset.range_zero, Finset.sum_empty, add_zero]
    · have hbeq : (rem == 0) = false := beq_false_of_ne h0
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      by_cases h64 : rem ≤ 64
      · simp only [h64, ↓reduceIte]
        exact ladNegSumSmall_ok rem cur baseIdx L W acc f hle hv
      · simp only [h64, ↓reduceIte]
        have hch : ∀ j < 64, (ladSlot (cur % 2 ^ (64 * W)) j W : ℤ) = f (baseIdx + j) + (2 ^ (W - 1) : ℤ) := by
          intro j hj
          have hs : ladSlot (cur % 2 ^ (64 * W)) j W = ladSlot cur j W := by
            unfold ladSlot
            rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
            have hfac : 2 ^ (64 * W) = 2 ^ (j * W) * (2 ^ W * 2 ^ ((63 - j) * W)) := by
              have : 64 * W = j * W + W + (63 - j) * W := by
                have : 64 = j + 1 + (63 - j) := by omega
                calc 64 * W = (j + 1 + (63 - j)) * W := by rw [← this]
                  _ = j * W + W + (63 - j) * W := by ring
              rw [this, pow_add, pow_add]; ring
            have hrew : cur = cur % 2 ^ (64 * W) + (cur / 2 ^ (64 * W) * 2 ^ ((63 - j) * W) * 2 ^ W) * 2 ^ (j * W) := by
              have hdm := Nat.div_add_mod cur (2 ^ (64 * W))
              calc cur = cur % 2 ^ (64 * W) + cur / 2 ^ (64 * W) * 2 ^ (64 * W) := by linarith
                _ = cur % 2 ^ (64 * W) + cur / 2 ^ (64 * W) * (2 ^ (j * W) * (2 ^ W * 2 ^ ((63 - j) * W))) := by rw [hfac]
                _ = cur % 2 ^ (64 * W) + (cur / 2 ^ (64 * W) * 2 ^ ((63 - j) * W) * 2 ^ W) * 2 ^ (j * W) := by ring
            conv_rhs => rw [hrew]
            rw [Nat.add_mul_div_right _ _ (Nat.pow_pos (by omega)), Nat.add_mul_mod_self_right]
          rw [hs]; exact hv j (by omega)
        have hsh : ∀ j < rem - 64, (ladSlot (cur >>> (64 * W)) j W : ℤ) = f (baseIdx + 64 + j) + (2 ^ (W - 1) : ℤ) := by
          intro j hj
          have hs : ladSlot (cur >>> (64 * W)) j W = ladSlot cur (64 + j) W := by
            unfold ladSlot
            rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
            rw [Nat.div_div_eq_div_mul, ← pow_add, ← Nat.add_mul]
          rw [hs, hv (64 + j) (by omega)]
          congr 2; omega
        rw [ih (rem - 64) (by omega) (cur >>> (64 * W)) (baseIdx + 64) L W _ f (by omega) hsh]
        rw [ladNegSumSmall_ok 64 (cur % 2 ^ (64 * W)) baseIdx L W acc f (by omega) hch]
        have hsplit : ∑ j ∈ Finset.range rem, max 0 (-f (baseIdx + j)) =
            (∑ j ∈ Finset.range 64, max 0 (-f (baseIdx + j))) +
            ∑ j ∈ Finset.range (rem - 64), max 0 (-f (baseIdx + 64 + j)) := by
          have h1 : Finset.range rem = Finset.range 64 ∪ Finset.Ico 64 rem := by
            ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
          have hd : Disjoint (Finset.range 64) (Finset.Ico 64 rem) := by
            rw [Finset.disjoint_left]; intro x h1 h2; rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega
          rw [h1, Finset.sum_union hd]
          congr 1
          refine Finset.sum_bij (fun x _ => x - 64) ?_ ?_ ?_ ?_
          · intro x hx; rw [Finset.mem_Ico] at hx; rw [Finset.mem_range]; omega
          · intro x1 hx1 x2 hx2 h; rw [Finset.mem_Ico] at hx1 hx2; omega
          · intro y hy; rw [Finset.mem_range] at hy; exact ⟨64 + y, Finset.mem_Ico.mpr (by omega), by omega⟩
          · intro x hx; rw [Finset.mem_Ico] at hx; congr 3; omega
        rw [hsplit]; ring

theorem ladNegSumFast_ok (v count L W acc : ℕ) (f : ℕ → ℤ) (hc : count ≤ L) (hv : ladVecOk W L f v) :
    (ladNegSumFast v count W acc : ℤ) = (acc : ℤ) + ∑ j ∈ Finset.range count, max 0 (-f j) := by
  unfold ladNegSumFast
  have h := ladNegSumFastGo_ok count v 0 L W acc f (by omega) (fun j hj => by simpa using hv.2 j (by omega))
  simpa using h

-- Triple block checker soundness
theorem ladCheckTripleLoHi_ok (fuel : ℕ) :
    ∀ (v m0 L W P Lu U pos : ℕ) (f : ℕ → ℤ),
    2 ≤ W → 0 < P → Lu ≤ 2 ^ (W - 2) → (m0 + L) / P + U + 1 ≤ 2 ^ (W - 2) →
    ladVecOk W L (fun i => f (m0 + i)) v →
    ladCheckTripleLoHi v m0 L W P Lu U pos fuel = true →
    ∀ i, pos ≤ i → i < L →
      ((((m0 + i) / P : ℕ) : ℤ) - (Lu : ℤ) ≤ f (m0 + i)) ∧
      (f (m0 + i) ≤ (((m0 + i) / P : ℕ) : ℤ) + (U : ℤ)) := by
  induction fuel with
  | zero =>
    intro v m0 L W P Lu U pos f _ _ _ _ _ hchk i h1 h2
    simp [ladCheckTripleLoHi] at hchk; omega
  | succ k ih =>
    intro v m0 L W P Lu U pos f hW hP hLu hU hv hchk i h1 h2
    unfold ladCheckTripleLoHi at hchk
    by_cases hLpos : L ≤ pos
    · omega
    · simp only [hLpos, ↓reduceIte] at hchk
      set q := (m0 + pos) / P
      set nextEdge := (q + 1) * P - m0
      set hi := if nextEdge < L then nextEdge else L
      have hpos_lt_hi : pos < hi := by
        have hlt : m0 + pos < (q + 1) * P := by
          have hdm := Nat.div_add_mod (m0 + pos) P
          have hml := Nat.mod_lt (m0 + pos) hP
          dsimp only [q]; nlinarith
        dsimp only [hi, nextEdge]; split_ifs <;> omega
      have hhi_le : hi ≤ L := by dsimp only [hi]; split_ifs <;> omega
      change (if (if q ≤ Lu then ladCheckGe (v + ladRangeMask pos hi W (Lu - q)) pos hi L W 0
            else ladCheckGe v pos hi L W (q - Lu)) && ladCheckLe v pos hi L W (q + U)
          then ladCheckTripleLoHi v m0 L W P Lu U hi k else false) = true at hchk
      by_cases hboth :
          ((if q ≤ Lu then ladCheckGe (v + ladRangeMask pos hi W (Lu - q)) pos hi L W 0
            else ladCheckGe v pos hi L W (q - Lu)) && ladCheckLe v pos hi L W (q + U)) = true
      swap; · simp only [hboth, ↓reduceIte, Bool.false_eq_true] at hchk
      simp only [hboth, ↓reduceIte] at hchk
      simp only [Bool.and_eq_true] at hboth
      rcases hboth with ⟨hokLo, hokHi⟩
      by_cases hilt : i < hi
      · have hq_eq : (m0 + i) / P = q := by
          have hlo_q : q * P ≤ m0 + i := by
            have := Nat.div_mul_le_self (m0 + pos) P; dsimp only [q]; omega
          have hhi_q : m0 + i < (q + 1) * P := by
            have : hi ≤ nextEdge := by dsimp only [hi]; split_ifs <;> omega
            dsimp only [nextEdge] at this; omega
          exact Nat.div_eq_of_lt_le hlo_q (by linarith)
        have hqU : q + U + 1 ≤ 2 ^ (W - 2) := by
          have hqle : q ≤ (m0 + L) / P := by dsimp only [q]; exact Nat.div_le_div_right (by omega)
          omega
        have hub := ladCheckLe_ok v pos hi L W (q + U) hW (by omega) hhi_le hqU _ hv hokHi i h1 hilt
        have hlb : (q : ℤ) - (Lu : ℤ) ≤ f (m0 + i) := by
          by_cases hqL : q ≤ Lu
          · simp only [hqL, ↓reduceIte] at hokLo
            -- Show ladVecOk W L (fun j => if pos ≤ j ∧ j < hi then f (m0 + j) + (Lu - q) else f (m0 + j)) (v + ladRangeMask pos hi W (Lu - q))
            unfold ladCheckLe at hokHi
            split_ifs at hokHi with hsafeV
            have ⟨hvlt, hbv⟩ := ladSafeSlots_ok v L W hW hsafeV
            let a : ℕ → ℕ := fun j => ladSlot v j W
            let b : ℕ → ℕ := fun j => if pos ≤ j ∧ j < hi then a j + (Lu - q) else a j
            have hb_lt : ∀ j < L, b j < 2 ^ W := by
              intro j hj; dsimp only [b]; split_ifs
              · have := hbv j hj
                have hpowW : 2 ^ W = 4 * 2 ^ (W - 2) := by
                  have : W = (W - 2) + 2 := by omega
                  conv_lhs => rw [this, pow_add]
                  ring
                have hLuq : Lu - q ≤ 2 ^ (W - 2) := le_trans (Nat.sub_le Lu q) hLu
                dsimp only [a]; omega
              · exact Nat.mod_lt _ (Nat.pow_pos (by omega))
            have hadd_eq : v + ladRangeMask pos hi W (Lu - q) = ∑ j ∈ Finset.range L, b j * 2 ^ (j * W) := by
              rw [ladVec_eq_sum L W v hvlt, ladRangeMask_eq pos hi W (Lu - q) (by omega) (by omega)]
              have hs : Finset.range L = Finset.range pos ∪ Finset.Ico pos hi ∪ Finset.Ico hi L := by
                ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
              have hd1 : Disjoint (Finset.range pos) (Finset.Ico pos hi) := by
                rw [Finset.disjoint_left]; intro x hx1 hx2; rw [Finset.mem_range] at hx1; rw [Finset.mem_Ico] at hx2; omega
              have hd2 : Disjoint (Finset.range pos ∪ Finset.Ico pos hi) (Finset.Ico hi L) := by
                rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico] at hx1 hx2; omega
              rw [hs, Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_union hd1]
              have hlo_e : ∑ j ∈ Finset.range pos, b j * 2 ^ (j * W) = ∑ j ∈ Finset.range pos, a j * 2 ^ (j * W) :=
                Finset.sum_congr rfl (fun j hj => by rw [Finset.mem_range] at hj; dsimp only [b]; simp [show ¬(pos ≤ j ∧ j < hi) by omega])
              have hhi_e : ∑ j ∈ Finset.Ico hi L, b j * 2 ^ (j * W) = ∑ j ∈ Finset.Ico hi L, a j * 2 ^ (j * W) :=
                Finset.sum_congr rfl (fun j hj => by rw [Finset.mem_Ico] at hj; dsimp only [b]; simp [show ¬(pos ≤ j ∧ j < hi) by omega])
              have hmid_e : (∑ j ∈ Finset.Ico pos hi, a j * 2 ^ (j * W)) + ∑ j ∈ Finset.Ico pos hi, (Lu - q) * 2 ^ (j * W) =
                  ∑ j ∈ Finset.Ico pos hi, b j * 2 ^ (j * W) := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl (fun j hj => ?_)
                rw [Finset.mem_Ico] at hj; dsimp only [b]; simp only [hj.1, hj.2, and_self, ↓reduceIte]; ring
              rw [hlo_e, hhi_e]; linarith
            have hv_shift : ladVecOk W L (fun j => if pos ≤ j ∧ j < hi then f (m0 + j) + ((Lu - q : ℕ) : ℤ) else f (m0 + j)) (v + ladRangeMask pos hi W (Lu - q)) := by
              refine ⟨by rw [hadd_eq]; exact ladSum_lt L W b hb_lt, ?_⟩
              intro j hj
              rw [hadd_eq, ladSlot_sum_eq L W b hb_lt j hj]
              dsimp only [b]; split_ifs
              · push_cast; have := hv.2 j hj; dsimp only [a]; linarith
              · exact hv.2 j hj
            have hge0 := ladCheckGe_ok _ pos hi L W 0 hW (by omega) hhi_le (by omega) _ hv_shift hokLo i h1 hilt
            simp only [h1, hilt, and_self, ↓reduceIte, Nat.cast_zero] at hge0
            have hsub : ((Lu - q : ℕ) : ℤ) = (Lu : ℤ) - (q : ℤ) := by omega
            linarith
          · simp only [hqL, ↓reduceIte] at hokLo
            have hge := ladCheckGe_ok v pos hi L W (q - Lu) hW (by omega) hhi_le (by omega) _ hv hokLo i h1 hilt
            have hsub : ((q - Lu : ℕ) : ℤ) = (q : ℤ) - (Lu : ℤ) := by omega
            linarith
        rw [hq_eq]
        exact ⟨hlb, by push_cast at hub; exact hub⟩
      · exact ih v m0 L W P Lu U hi f hW hP hLu hU hv hchk i (by omega) h2

theorem ladRunTripleGo_ok (rem : ℕ) :
    ∀ (m0 : ℕ) (cs : List (ℕ × Nat)) (sAcc sOut P N Lu U L W : ℕ) (ds : List ℕ),
    4 ≤ W → 2 ≤ L → 0 < P → (m0 = 0 ∨ 2 ≤ m0) → Lu ≤ 2 ^ (W - 2) → (m0 + rem * L) / P + U + 1 ≤ 2 ^ (W - 2) →
    (∀ d ∈ ds, 1 ≤ d ∧ d ≤ L) →
    carriesOk W ds (diffPow 1 delta0) m0 cs →
    ladRunTripleGo rem m0 cs sAcc P N Lu U L W = some sOut →
    let f := divSteps ds (diffPow 1 delta0)
    (sOut : ℤ) = (sAcc : ℤ) + ∑ k ∈ Finset.Ico m0 (m0 + rem * L), (if k ≤ N then max 0 (-f k) else 0) ∧
    (∀ k, m0 ≤ k → k < m0 + rem * L → (((k / P : ℕ) : ℤ) - (Lu : ℤ) ≤ f k)) ∧
    (∀ k, m0 ≤ k → k < m0 + rem * L → f k ≤ (((k / P : ℕ) : ℤ) + (U : ℤ))) ∧
    (∀ k, m0 ≤ k → k < m0 + rem * L → N < k → 0 ≤ f k) := by
  induction rem with
  | zero =>
    intro m0 cs sAcc sOut P N Lu U L W ds _ _ _ _ _ _ _ _ hrun
    simp only [ladRunTripleGo, Option.some.injEq] at hrun
    subst hrun
    refine ⟨by simp, fun k h1 h2 => by omega, fun k h1 h2 => by omega, fun k h1 h2 => by omega⟩
  | succ k ih =>
    intro m0 cs sAcc sOut P N Lu U L W ds hW hL hP hm0 hLu hU hds hcs hrun
    unfold ladRunTripleGo at hrun
    cases hst : ladBlockDivSteps (ladBlockInitDiff1 m0 L W) cs L W 15 with
    | none => rw [hst] at hrun; simp at hrun
    | some p =>
      rcases p with ⟨v, cs'⟩
      rw [hst] at hrun
      by_cases hchk : ladCheckTripleBlock v m0 L W P N Lu U = true
      swap; · simp [hchk] at hrun
      simp only [hchk, ↓reduceIte] at hrun
      have hv0 := ladBlockInitDiff1_ok m0 L W hL hW hm0
      have ⟨hv, hcs'⟩ := ladBlockDivSteps_ok ds _ v L W 15 m0 cs cs' (diffPow 1 delta0) (by omega) hds hv0 hcs hst
      have hrec := ih (m0 + L) cs' _ sOut P N Lu U L W ds hW hL hP (Or.inr (by omega)) hLu (by
        have : m0 + L + k * L = m0 + (k + 1) * L := by ring
        rwa [this]) hds hcs' hrun
      have hadd : m0 + L + k * L = m0 + (k + 1) * L := by ring
      rw [hadd] at hrec
      unfold ladCheckTripleBlock at hchk
      simp only [Bool.and_eq_true] at hchk
      rcases hchk with ⟨hlohi, hnn⟩
      have hLH := ladCheckTripleLoHi_ok 16 v m0 L W P Lu U 0 (divSteps ds (diffPow 1 delta0)) (by omega) hP hLu
        (by
          have : m0 + L ≤ m0 + (k + 1) * L := by nlinarith
          have := Nat.div_le_div_right (c := P) this
          omega) hv hlohi
      have hNN : ∀ i < L, N < m0 + i → 0 ≤ divSteps ds (diffPow 1 delta0) (m0 + i) := by
        intro i hi hNi
        have hnotle : ¬(m0 + L ≤ N + 1) := by omega
        simp only [hnotle, ↓reduceIte] at hnn
        have hlo_le : (if m0 ≤ N + 1 then N + 1 - m0 else 0) ≤ i := by split_ifs <;> omega
        have := ladCheckGe_ok v _ L L W 0 (by omega) (by split_ifs <;> omega) le_rfl (by omega) _ hv hnn i hlo_le hi
        simpa using this
      have hsum_blk : ((if m0 ≤ N then ladNegSumFast v (if N + 1 - m0 < L then N + 1 - m0 else L) W sAcc else sAcc : ℕ) : ℤ) =
          (sAcc : ℤ) + ∑ j ∈ Finset.Ico m0 (m0 + L), (if j ≤ N then max 0 (-divSteps ds (diffPow 1 delta0) j) else 0) := by
        by_cases hmN : m0 ≤ N
        · simp only [hmN, ↓reduceIte]
          set cnt := if N + 1 - m0 < L then N + 1 - m0 else L
          have hcnt : cnt ≤ L := by dsimp only [cnt]; split_ifs <;> omega
          rw [ladNegSumFast_ok v cnt L W sAcc (fun i => divSteps ds (diffPow 1 delta0) (m0 + i)) hcnt hv]
          congr 1
          rw [← Finset.sum_filter]
          refine Finset.sum_bij (fun j _ => m0 + j) ?_ ?_ ?_ ?_
          · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_filter, Finset.mem_Ico]
            dsimp only [cnt] at hj; split_ifs at hj <;> omega
          · intro j1 _ j2 _ h; omega
          · intro x hx; rw [Finset.mem_filter, Finset.mem_Ico] at hx
            exact ⟨x - m0, Finset.mem_range.mpr (by dsimp only [cnt]; split_ifs <;> omega), by omega⟩
          · intro j _; rfl
        · simp only [hmN, ↓reduceIte]
          have hzero : ∑ j ∈ Finset.Ico m0 (m0 + L), (if j ≤ N then max 0 (-divSteps ds (diffPow 1 delta0) j) else 0) = 0 :=
            Finset.sum_eq_zero (fun j hj => by rw [Finset.mem_Ico] at hj; simp [show ¬(j ≤ N) by omega])
          rw [hzero, add_zero]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hrec.1, hsum_blk, add_assoc]
        congr 1
        exact (Finset.sum_Ico_consecutive (f := fun j => if j ≤ N then max 0 (-divSteps ds (diffPow 1 delta0) j) else 0) (by omega) (by nlinarith))
      · intro j hj1 hj2
        by_cases hlt : j < m0 + L
        · have := (hLH (j - m0) (by omega) (by omega)).1
          have heq : m0 + (j - m0) = j := by omega
          rw [heq] at this; exact this
        · exact hrec.2.1 j (by omega) hj2
      · intro j hj1 hj2
        by_cases hlt : j < m0 + L
        · have := (hLH (j - m0) (by omega) (by omega)).2
          have heq : m0 + (j - m0) = j := by omega
          rw [heq] at this; exact this
        · exact hrec.2.2.1 j (by omega) hj2
      · intro j hj1 hj2 hjN
        by_cases hlt : j < m0 + L
        · have := hNN (j - m0) (by omega) (by omega)
          have heq : m0 + (j - m0) = j := by omega
          rw [heq] at this; exact this
        · exact hrec.2.2.2 j (by omega) hj2 hjN

theorem ladRunTriple_ok (ds : List ℕ) (P N Lu U L W blocks sOut : ℕ)
    (hW : 4 ≤ W) (hL : 2 ≤ L) (hP : 0 < P) (hLu : Lu ≤ 2 ^ (W - 2))
    (hU : (blocks * L) / P + U + 1 ≤ 2 ^ (W - 2))
    (hds : ∀ d ∈ ds, 1 ≤ d ∧ d ≤ L)
    (hrun : ladRunTriple ds P N Lu U L W blocks = some sOut) :
    let f := divSteps ds (diffPow 1 delta0)
    (sOut : ℤ) = ∑ k ∈ Finset.range (blocks * L), (if k ≤ N then max 0 (-f k) else 0) ∧
    (∀ k < blocks * L, (((k / P : ℕ) : ℤ) - (Lu : ℤ) ≤ f k)) ∧
    (∀ k < blocks * L, f k ≤ (((k / P : ℕ) : ℤ) + (U : ℤ))) ∧
    (∀ k < blocks * L, N < k → 0 ≤ f k) := by
  have h := ladRunTripleGo_ok blocks 0 (ladInitCarries ds W) 0 sOut P N Lu U L W ds hW hL hP (Or.inl rfl) hLu
    (by simpa using hU) hds (carriesOk_init W (by omega) ds (diffPow 1 delta0)) hrun
  simp only [Nat.cast_zero, zero_add, Nat.Ico_zero_eq_range] at h
  exact ⟨h.1, fun k hk => h.2.1 k (by omega) hk, fun k hk => h.2.2.1 k (by omega) hk, fun k hk hN => h.2.2.2 k (by omega) hk hN⟩

-- Pair sub-block checker soundness
theorem ladCheckPairSub_ok (fuel : ℕ) :
    ∀ (v m0 L W Q C step pos : ℕ) (g : ℕ → ℤ),
    2 ≤ W → 0 < Q →
    ((m0 + L + C) ^ 3) / (4 * Q) + 1 ≤ 2 ^ (W - 2) →
    ((m0 + L) ^ 3 + 48 * Q) / (48 * Q) ≤ 2 ^ (W - 2) →
    ladVecOk W L (fun i => g (m0 + i)) v →
    ladCheckPairSub v m0 L W Q C step pos fuel = true →
    ∀ i, pos ≤ i → i < L →
      (4 * (Q : ℤ) * g (m0 + i) ≤ (((m0 + i : ℕ) : ℤ) + (C : ℤ)) ^ 3) ∧
      (6000 ≤ m0 + i → (((m0 + i : ℕ) : ℤ) - 6000) ^ 3 ≤ 48 * (Q : ℤ) * g (m0 + i)) := by
  induction fuel with
  | zero =>
    intro v m0 L W Q C step pos g _ _ _ _ _ hchk i h1 h2
    simp [ladCheckPairSub] at hchk; omega
  | succ k ih =>
    intro v m0 L W Q C step pos g hW hQ hcap hreq hv hchk i h1 h2
    unfold ladCheckPairSub at hchk
    by_cases hLpos : L ≤ pos
    · omega
    · simp only [hLpos, ↓reduceIte] at hchk
      set hi := if pos + step < L then pos + step else L
      have hpos_le_hi : pos ≤ hi := by dsimp only [hi]; split_ifs <;> omega
      have hhi_le : hi ≤ L := by dsimp only [hi]; split_ifs <;> omega
      set cap := ((m0 + pos + C) ^ 3) / (4 * Q)
      change (if ladCheckLe v pos hi L W cap &&
            (if m0 + hi ≤ 6000 then true
             else ladCheckGe v (if m0 + pos < 6000 then 6000 - m0 else pos) hi L W
               (((m0 + hi - 1 - 6000) ^ 3 + 48 * Q - 1) / (48 * Q)))
          then ladCheckPairSub v m0 L W Q C step hi k else false) = true at hchk
      by_cases hboth :
          (ladCheckLe v pos hi L W cap &&
            (if m0 + hi ≤ 6000 then true
             else ladCheckGe v (if m0 + pos < 6000 then 6000 - m0 else pos) hi L W
               (((m0 + hi - 1 - 6000) ^ 3 + 48 * Q - 1) / (48 * Q)))) = true
      swap; · simp only [hboth, ↓reduceIte, Bool.false_eq_true] at hchk
      simp only [hboth, ↓reduceIte] at hchk
      simp only [Bool.and_eq_true] at hboth
      rcases hboth with ⟨hokUb, hokLb⟩
      by_cases hilt : i < hi
      · have hcap_le : cap + 1 ≤ 2 ^ (W - 2) := by
          have : (m0 + pos + C) ^ 3 ≤ (m0 + L + C) ^ 3 := Nat.pow_le_pow_left (by omega) 3
          have := Nat.div_le_div_right (c := 4 * Q) this
          omega
        have hub0 := ladCheckLe_ok v pos hi L W cap hW hpos_le_hi hhi_le hcap_le _ hv hokUb i h1 hilt
        have hub : 4 * (Q : ℤ) * g (m0 + i) ≤ (((m0 + i : ℕ) : ℤ) + (C : ℤ)) ^ 3 := by
          have h1' : 4 * Q * cap ≤ (m0 + pos + C) ^ 3 := Nat.mul_div_le _ _
          have h2' : (m0 + pos + C) ^ 3 ≤ (m0 + i + C) ^ 3 := Nat.pow_le_pow_left (by omega) 3
          have h3' : (4 * (Q : ℤ)) * (cap : ℤ) ≤ (((m0 + i : ℕ) : ℤ) + (C : ℤ)) ^ 3 := by
            have : 4 * Q * cap ≤ (m0 + i + C) ^ 3 := le_trans h1' h2'
            exact_mod_cast this
          nlinarith
        refine ⟨hub, ?_⟩
        intro h6000
        have hnotle : ¬(m0 + hi ≤ 6000) := by omega
        simp only [hnotle, ↓reduceIte] at hokLb
        set lbLo := if m0 + pos < 6000 then 6000 - m0 else pos
        set req := ((m0 + hi - 1 - 6000) ^ 3 + 48 * Q - 1) / (48 * Q)
        have hreq_le : req ≤ 2 ^ (W - 2) := by
          have h1' : (m0 + hi - 1 - 6000) ^ 3 ≤ (m0 + L) ^ 3 := Nat.pow_le_pow_left (by omega) 3
          have h2' : (m0 + hi - 1 - 6000) ^ 3 + 48 * Q - 1 ≤ (m0 + L) ^ 3 + 48 * Q := by omega
          have := Nat.div_le_div_right (c := 48 * Q) h2'
          omega
        have hlb0 := ladCheckGe_ok v lbLo hi L W req hW (by dsimp only [lbLo]; split_ifs <;> omega) hhi_le hreq_le _ hv hokLb i
          (by dsimp only [lbLo]; split_ifs <;> omega) hilt
        have hceil : (m0 + hi - 1 - 6000) ^ 3 ≤ 48 * Q * req := by
          have hdm := Nat.div_add_mod ((m0 + hi - 1 - 6000) ^ 3 + 48 * Q - 1) (48 * Q)
          have hml := Nat.mod_lt ((m0 + hi - 1 - 6000) ^ 3 + 48 * Q - 1) (show 0 < 48 * Q by omega)
          dsimp only [req]; omega
        have hmono : (m0 + i - 6000) ^ 3 ≤ (m0 + hi - 1 - 6000) ^ 3 := Nat.pow_le_pow_left (by omega) 3
        have h3' : (((m0 + i : ℕ) : ℤ) - 6000) ^ 3 ≤ 48 * (Q : ℤ) * (req : ℤ) := by
          have : (m0 + i - 6000) ^ 3 ≤ 48 * Q * req := le_trans hmono hceil
          have hsub : ((m0 + i - 6000 : ℕ) : ℤ) = ((m0 + i : ℕ) : ℤ) - 6000 := by omega
          rw [← hsub]; exact_mod_cast this
        nlinarith
      · exact ih v m0 L W Q C step hi g hW hQ hcap hreq hv hchk i (by omega) h2

theorem ladRunPairGo_ok (rem : ℕ) :
    ∀ (m0 : ℕ) (cs : List (ℕ × ℕ)) (sAcc sOut Q C Ng L W step : ℕ) (ds : List ℕ),
    4 ≤ W → 3 ≤ L → 0 < Q → (m0 = 0 ∨ 3 ≤ m0) →
    ((m0 + rem * L + C) ^ 3) / (4 * Q) + 1 ≤ 2 ^ (W - 2) →
    ((m0 + rem * L) ^ 3 + 48 * Q) / (48 * Q) ≤ 2 ^ (W - 2) →
    (∀ d ∈ ds, 1 ≤ d ∧ d ≤ L) →
    carriesOk W ds (diffPow 2 delta0) m0 cs →
    ladRunPairGo rem m0 cs sAcc Q C Ng L W step = some sOut →
    let g := divSteps ds (diffPow 2 delta0)
    (sOut : ℤ) = (sAcc : ℤ) + ∑ k ∈ Finset.Ico m0 (m0 + rem * L), (if k ≤ Ng then max 0 (-g k) else 0) ∧
    (∀ k, m0 ≤ k → k < m0 + rem * L → Ng < k → 0 ≤ g k) ∧
    (∀ k, m0 ≤ k → k < m0 + rem * L → 4 * (Q : ℤ) * g k ≤ ((k : ℤ) + (C : ℤ)) ^ 3) ∧
    (∀ k, m0 ≤ k → k < m0 + rem * L → 6000 ≤ k → ((k : ℤ) - 6000) ^ 3 ≤ 48 * (Q : ℤ) * g k) := by
  induction rem with
  | zero =>
    intro m0 cs sAcc sOut Q C Ng L W step ds _ _ _ _ _ _ _ _ hrun
    simp only [ladRunPairGo, Option.some.injEq] at hrun; subst hrun
    refine ⟨by simp, fun k h1 h2 => by omega, fun k h1 h2 => by omega, fun k h1 h2 => by omega⟩
  | succ k ih =>
    intro m0 cs sAcc sOut Q C Ng L W step ds hW hL hQ hm0 hcap hreq hds hcs hrun
    unfold ladRunPairGo at hrun
    cases hst : ladBlockDivSteps (ladBlockInitDiff2 m0 L W) cs L W 15 with
    | none => rw [hst] at hrun; simp at hrun
    | some p =>
      rcases p with ⟨v, cs'⟩
      rw [hst] at hrun
      by_cases hchk : ladCheckPairBlock v m0 L W Q C Ng step = true
      swap; · simp [hchk] at hrun
      simp only [hchk, ↓reduceIte] at hrun
      have hv0 := ladBlockInitDiff2_ok m0 L W hL hW hm0
      have ⟨hv, hcs'⟩ := ladBlockDivSteps_ok ds _ v L W 15 m0 cs cs' (diffPow 2 delta0) (by omega) hds hv0 hcs hst
      have hadd : m0 + L + k * L = m0 + (k + 1) * L := by ring
      have hrec := ih (m0 + L) cs' _ sOut Q C Ng L W step ds hW hL hQ (Or.inr (by omega))
        (by rwa [hadd]) (by rwa [hadd]) hds hcs' hrun
      rw [hadd] at hrec
      unfold ladCheckPairBlock at hchk
      simp only [Bool.and_eq_true] at hchk
      rcases hchk with ⟨hnn, hsub⟩
      have hle_blk : m0 + L ≤ m0 + (k + 1) * L := by nlinarith
      have hSUB := ladCheckPairSub_ok 64 v m0 L W Q C step 0 (divSteps ds (diffPow 2 delta0)) (by omega) hQ
        (le_trans (Nat.add_le_add_right (Nat.div_le_div_right (Nat.pow_le_pow_left (by nlinarith) 3)) 1) hcap)
        (le_trans (Nat.div_le_div_right (Nat.add_le_add_right (Nat.pow_le_pow_left hle_blk 3) (48 * Q))) hreq) hv hsub
      have hNN : ∀ i < L, Ng < m0 + i → 0 ≤ divSteps ds (diffPow 2 delta0) (m0 + i) := by
        intro i hi hNi
        have hnotle : ¬(m0 + L ≤ Ng + 1) := by omega
        simp only [hnotle, ↓reduceIte] at hnn
        have hloL : (if m0 ≤ Ng + 1 then Ng + 1 - m0 else 0) ≤ L := by split_ifs <;> omega
        have hloi : (if m0 ≤ Ng + 1 then Ng + 1 - m0 else 0) ≤ i := by split_ifs <;> omega
        have := ladCheckGe_ok v (if m0 ≤ Ng + 1 then Ng + 1 - m0 else 0) L L W 0 (by omega) hloL le_rfl (Nat.zero_le _) _ hv hnn i hloi hi
        simpa using this
      have hsum_blk : ((if m0 ≤ Ng then ladNegSumFast v (if Ng + 1 - m0 < L then Ng + 1 - m0 else L) W sAcc else sAcc : ℕ) : ℤ) =
          (sAcc : ℤ) + ∑ j ∈ Finset.Ico m0 (m0 + L), (if j ≤ Ng then max 0 (-divSteps ds (diffPow 2 delta0) j) else 0) := by
        by_cases hmN : m0 ≤ Ng
        · simp only [hmN, ↓reduceIte]
          set cnt := if Ng + 1 - m0 < L then Ng + 1 - m0 else L
          rw [ladNegSumFast_ok v cnt L W sAcc (fun i => divSteps ds (diffPow 2 delta0) (m0 + i)) (by dsimp only [cnt]; split_ifs <;> omega) hv]
          congr 1; rw [← Finset.sum_filter]
          refine Finset.sum_bij (fun j _ => m0 + j) ?_ ?_ ?_ ?_
          · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_filter, Finset.mem_Ico]; dsimp only [cnt] at hj; split_ifs at hj <;> omega
          · intro j1 _ j2 _ h; omega
          · intro x hx; rw [Finset.mem_filter, Finset.mem_Ico] at hx; exact ⟨x - m0, Finset.mem_range.mpr (by dsimp only [cnt]; split_ifs <;> omega), by omega⟩
          · intro j _; rfl
        · simp only [hmN, ↓reduceIte]
          rw [Finset.sum_eq_zero (fun j hj => by rw [Finset.mem_Ico] at hj; simp [show ¬(j ≤ Ng) by omega]), add_zero]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hrec.1, hsum_blk, add_assoc]; congr 1
        exact (Finset.sum_Ico_consecutive (f := fun j => if j ≤ Ng then max 0 (-divSteps ds (diffPow 2 delta0) j) else 0) (by omega) (by nlinarith))
      · intro j hj1 hj2 hjN
        by_cases hlt : j < m0 + L
        · have := hNN (j - m0) (by omega) (by omega); have heq : m0 + (j - m0) = j := by omega
          rw [heq] at this
          exact this
        · exact hrec.2.1 j (by omega) hj2 hjN
      · intro j hj1 hj2
        by_cases hlt : j < m0 + L
        · have := (hSUB (j - m0) (by omega) (by omega)).1; have heq : m0 + (j - m0) = j := by omega
          rw [heq] at this
          exact this
        · exact hrec.2.2.1 j (by omega) hj2
      · intro j hj1 hj2 h6
        by_cases hlt : j < m0 + L
        · have := (hSUB (j - m0) (by omega) (by omega)).2 (by omega); have heq : m0 + (j - m0) = j := by omega
          rw [heq] at this
          exact this
        · exact hrec.2.2.2 j (by omega) hj2 h6

theorem ladRunPair_ok (ds : List ℕ) (Q C Ng L W step blocks sOut : ℕ)
    (hW : 4 ≤ W) (hL : 3 ≤ L) (hQ : 0 < Q)
    (hcap : ((blocks * L + C) ^ 3) / (4 * Q) + 1 ≤ 2 ^ (W - 2))
    (hreq : ((blocks * L) ^ 3 + 48 * Q) / (48 * Q) ≤ 2 ^ (W - 2))
    (hds : ∀ d ∈ ds, 1 ≤ d ∧ d ≤ L)
    (hrun : ladRunPair ds Q C Ng L W step blocks = some sOut) :
    let g := divSteps ds (diffPow 2 delta0)
    (sOut : ℤ) = ∑ k ∈ Finset.range (blocks * L), (if k ≤ Ng then max 0 (-g k) else 0) ∧
    (∀ k < blocks * L, Ng < k → 0 ≤ g k) ∧
    (∀ k < blocks * L, 4 * (Q : ℤ) * g k ≤ ((k : ℤ) + (C : ℤ)) ^ 3) ∧
    (∀ k < blocks * L, 6000 ≤ k → ((k : ℤ) - 6000) ^ 3 ≤ 48 * (Q : ℤ) * g k) := by
  have h := ladRunPairGo_ok blocks 0 (ladInitCarries ds W) 0 sOut Q C Ng L W step ds hW hL hQ (Or.inl rfl)
    (by simpa using hcap) (by simpa using hreq) hds (carriesOk_init W (by omega) ds (diffPow 2 delta0)) hrun
  simp only [Nat.cast_zero, zero_add, Nat.Ico_zero_eq_range] at h
  exact ⟨h.1, fun k hk hN => h.2.1 k (by omega) hk hN, fun k hk => h.2.2.1 k (by omega) hk, fun k hk h6 => h.2.2.2 k (by omega) hk h6⟩

-- Quad sub-block checker soundness
theorem ladCheckQuadSub_ok (fuel : ℕ) :
    ∀ (v m0 L W R Ch step pos : ℕ) (h : ℕ → ℤ),
    2 ≤ W → 0 < R →
    ((m0 + L + Ch) ^ 7) / (1024 * R) + 1 ≤ 2 ^ (W - 2) →
    ((m0 + L) ^ 7 + 3000000 * R) / (3000000 * R) ≤ 2 ^ (W - 2) →
    ladVecOk W L (fun i => h (m0 + i)) v →
    ladCheckQuadSub v m0 L W R Ch step pos fuel = true →
    ∀ i, pos ≤ i → i < L →
      (1024 * (R : ℤ) * h (m0 + i) ≤ (((m0 + i : ℕ) : ℤ) + (Ch : ℤ)) ^ 7) ∧
      (3000 ≤ m0 + i → (((m0 + i : ℕ) : ℤ) - 3000) ^ 7 ≤ 3000000 * (R : ℤ) * h (m0 + i)) := by
  induction fuel with
  | zero =>
    intro v m0 L W R Ch step pos h _ _ _ _ _ hchk i h1 h2
    simp [ladCheckQuadSub] at hchk; omega
  | succ k ih =>
    intro v m0 L W R Ch step pos h hW hR hcap hreq hv hchk i h1 h2
    unfold ladCheckQuadSub at hchk
    by_cases hLpos : L ≤ pos
    · omega
    · simp only [hLpos, ↓reduceIte] at hchk
      set hi := if pos + step < L then pos + step else L
      have hpos_le_hi : pos ≤ hi := by dsimp only [hi]; split_ifs <;> omega
      have hhi_le : hi ≤ L := by dsimp only [hi]; split_ifs <;> omega
      set cap := ((m0 + pos + Ch) ^ 7) / (1024 * R)
      change (if ladCheckLe v pos hi L W cap &&
            (if m0 + hi ≤ 3000 then true
             else ladCheckGe v (if m0 + pos < 3000 then 3000 - m0 else pos) hi L W
               (((m0 + hi - 1 - 3000) ^ 7 + 3000000 * R - 1) / (3000000 * R)))
          then ladCheckQuadSub v m0 L W R Ch step hi k else false) = true at hchk
      by_cases hboth :
          (ladCheckLe v pos hi L W cap &&
            (if m0 + hi ≤ 3000 then true
             else ladCheckGe v (if m0 + pos < 3000 then 3000 - m0 else pos) hi L W
               (((m0 + hi - 1 - 3000) ^ 7 + 3000000 * R - 1) / (3000000 * R)))) = true
      swap; · simp only [hboth, ↓reduceIte, Bool.false_eq_true] at hchk
      simp only [hboth, ↓reduceIte] at hchk
      simp only [Bool.and_eq_true] at hboth
      rcases hboth with ⟨hokUb, hokLb⟩
      by_cases hilt : i < hi
      · have hcap_le : cap + 1 ≤ 2 ^ (W - 2) := by
          have := Nat.div_le_div_right (c := 1024 * R) (Nat.pow_le_pow_left (show m0 + pos + Ch ≤ m0 + L + Ch by omega) 7)
          omega
        have hub0 := ladCheckLe_ok v pos hi L W cap hW hpos_le_hi hhi_le hcap_le _ hv hokUb i h1 hilt
        have hub : 1024 * (R : ℤ) * h (m0 + i) ≤ (((m0 + i : ℕ) : ℤ) + (Ch : ℤ)) ^ 7 := by
          have h1' : 1024 * R * cap ≤ (m0 + pos + Ch) ^ 7 := Nat.mul_div_le _ _
          have h2' : (m0 + pos + Ch) ^ 7 ≤ (m0 + i + Ch) ^ 7 := Nat.pow_le_pow_left (by omega) 7
          have h3' : (1024 * (R : ℤ)) * (cap : ℤ) ≤ (((m0 + i : ℕ) : ℤ) + (Ch : ℤ)) ^ 7 := by
            have : 1024 * R * cap ≤ (m0 + i + Ch) ^ 7 := le_trans h1' h2'
            exact_mod_cast this
          nlinarith
        refine ⟨hub, ?_⟩
        intro h3000
        have hnotle : ¬(m0 + hi ≤ 3000) := by omega
        simp only [hnotle, ↓reduceIte] at hokLb
        set lbLo := if m0 + pos < 3000 then 3000 - m0 else pos
        set req := ((m0 + hi - 1 - 3000) ^ 7 + 3000000 * R - 1) / (3000000 * R)
        have hreq_le : req ≤ 2 ^ (W - 2) := by
          have h1' : (m0 + hi - 1 - 3000) ^ 7 ≤ (m0 + L) ^ 7 := Nat.pow_le_pow_left (by omega) 7
          have := Nat.div_le_div_right (c := 3000000 * R) (show (m0 + hi - 1 - 3000) ^ 7 + 3000000 * R - 1 ≤ (m0 + L) ^ 7 + 3000000 * R by omega)
          omega
        have hlb0 := ladCheckGe_ok v lbLo hi L W req hW (by dsimp only [lbLo]; split_ifs <;> omega) hhi_le hreq_le _ hv hokLb i
          (by dsimp only [lbLo]; split_ifs <;> omega) hilt
        have hceil : (m0 + hi - 1 - 3000) ^ 7 ≤ 3000000 * R * req := by
          have hdm := Nat.div_add_mod ((m0 + hi - 1 - 3000) ^ 7 + 3000000 * R - 1) (3000000 * R)
          have hml := Nat.mod_lt ((m0 + hi - 1 - 3000) ^ 7 + 3000000 * R - 1) (show 0 < 3000000 * R by omega)
          dsimp only [req]; omega
        have hmono : (m0 + i - 3000) ^ 7 ≤ (m0 + hi - 1 - 3000) ^ 7 := Nat.pow_le_pow_left (by omega) 7
        have h3' : (((m0 + i : ℕ) : ℤ) - 3000) ^ 7 ≤ 3000000 * (R : ℤ) * (req : ℤ) := by
          have : (m0 + i - 3000) ^ 7 ≤ 3000000 * R * req := le_trans hmono hceil
          have hsub : ((m0 + i - 3000 : ℕ) : ℤ) = ((m0 + i : ℕ) : ℤ) - 3000 := by omega
          rw [← hsub]; exact_mod_cast this
        nlinarith
      · exact ih v m0 L W R Ch step hi h hW hR hcap hreq hv hchk i (by omega) h2

theorem ladRunQuadGo_ok (rem : ℕ) :
    ∀ (m0 : ℕ) (cs : List (ℕ × ℕ)) (sAcc sOut R Ch Nh L W step : ℕ) (ds : List ℕ),
    5 ≤ W → 5 ≤ L → 0 < R → (m0 = 0 ∨ 5 ≤ m0) →
    ((m0 + rem * L + Ch) ^ 7) / (1024 * R) + 1 ≤ 2 ^ (W - 2) →
    ((m0 + rem * L) ^ 7 + 3000000 * R) / (3000000 * R) ≤ 2 ^ (W - 2) →
    (∀ d ∈ ds, 1 ≤ d ∧ d ≤ L) →
    carriesOk W ds (diffPow 4 delta0) m0 cs →
    ladRunQuadGo rem m0 cs sAcc R Ch Nh L W step = some sOut →
    let h := divSteps ds (diffPow 4 delta0)
    (sOut : ℤ) = (sAcc : ℤ) + ∑ k ∈ Finset.Ico m0 (m0 + rem * L), (if k ≤ Nh then max 0 (-h k) else 0) ∧
    (∀ k, m0 ≤ k → k < m0 + rem * L → Nh < k → 0 ≤ h k) ∧
    (∀ k, m0 ≤ k → k < m0 + rem * L → 1024 * (R : ℤ) * h k ≤ ((k : ℤ) + (Ch : ℤ)) ^ 7) ∧
    (∀ k, m0 ≤ k → k < m0 + rem * L → 3000 ≤ k → ((k : ℤ) - 3000) ^ 7 ≤ 3000000 * (R : ℤ) * h k) := by
  induction rem with
  | zero =>
    intro m0 cs sAcc sOut R Ch Nh L W step ds _ _ _ _ _ _ _ _ hrun
    simp only [ladRunQuadGo, Option.some.injEq] at hrun; subst hrun
    refine ⟨by simp, fun k h1 h2 => by omega, fun k h1 h2 => by omega, fun k h1 h2 => by omega⟩
  | succ k ih =>
    intro m0 cs sAcc sOut R Ch Nh L W step ds hW hL hR hm0 hcap hreq hds hcs hrun
    unfold ladRunQuadGo at hrun
    cases hst : ladBlockDivSteps (ladBlockInitDiff4 m0 L W) cs L W 15 with
    | none => rw [hst] at hrun; simp at hrun
    | some p =>
      rcases p with ⟨v, cs'⟩
      rw [hst] at hrun
      by_cases hchk : ladCheckQuadBlock v m0 L W R Ch Nh step = true
      swap; · simp [hchk] at hrun
      simp only [hchk, ↓reduceIte] at hrun
      have hv0 := ladBlockInitDiff4_ok m0 L W hL hW hm0
      have ⟨hv, hcs'⟩ := ladBlockDivSteps_ok ds _ v L W 15 m0 cs cs' (diffPow 4 delta0) (by omega) hds hv0 hcs hst
      have hadd : m0 + L + k * L = m0 + (k + 1) * L := by ring
      have hrec := ih (m0 + L) cs' _ sOut R Ch Nh L W step ds hW hL hR (Or.inr (by omega))
        (by rwa [hadd]) (by rwa [hadd]) hds hcs' hrun
      rw [hadd] at hrec
      unfold ladCheckQuadBlock at hchk
      simp only [Bool.and_eq_true] at hchk
      rcases hchk with ⟨hnn, hsub⟩
      have hle_blk : m0 + L ≤ m0 + (k + 1) * L := by nlinarith
      have hSUB := ladCheckQuadSub_ok 64 v m0 L W R Ch step 0 (divSteps ds (diffPow 4 delta0)) (by omega) hR
        (le_trans (Nat.add_le_add_right (Nat.div_le_div_right (Nat.pow_le_pow_left (by nlinarith) 7)) 1) hcap)
        (le_trans (Nat.div_le_div_right (Nat.add_le_add_right (Nat.pow_le_pow_left hle_blk 7) (3000000 * R))) hreq) hv hsub
      have hNN : ∀ i < L, Nh < m0 + i → 0 ≤ divSteps ds (diffPow 4 delta0) (m0 + i) := by
        intro i hi hNi
        have hnotle : ¬(m0 + L ≤ Nh + 1) := by omega
        simp only [hnotle, ↓reduceIte] at hnn
        have hloL : (if m0 ≤ Nh + 1 then Nh + 1 - m0 else 0) ≤ L := by split_ifs <;> omega
        have hloi : (if m0 ≤ Nh + 1 then Nh + 1 - m0 else 0) ≤ i := by split_ifs <;> omega
        have := ladCheckGe_ok v (if m0 ≤ Nh + 1 then Nh + 1 - m0 else 0) L L W 0 (by omega) hloL le_rfl (Nat.zero_le _) _ hv hnn i hloi hi
        simpa using this
      have hsum_blk : ((if m0 ≤ Nh then ladNegSumFast v (if Nh + 1 - m0 < L then Nh + 1 - m0 else L) W sAcc else sAcc : ℕ) : ℤ) =
          (sAcc : ℤ) + ∑ j ∈ Finset.Ico m0 (m0 + L), (if j ≤ Nh then max 0 (-divSteps ds (diffPow 4 delta0) j) else 0) := by
        by_cases hmN : m0 ≤ Nh
        · simp only [hmN, ↓reduceIte]
          set cnt := if Nh + 1 - m0 < L then Nh + 1 - m0 else L
          rw [ladNegSumFast_ok v cnt L W sAcc (fun i => divSteps ds (diffPow 4 delta0) (m0 + i)) (by dsimp only [cnt]; split_ifs <;> omega) hv]
          congr 1; rw [← Finset.sum_filter]
          refine Finset.sum_bij (fun j _ => m0 + j) ?_ ?_ ?_ ?_
          · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_filter, Finset.mem_Ico]; dsimp only [cnt] at hj; split_ifs at hj <;> omega
          · intro j1 _ j2 _ h; omega
          · intro x hx; rw [Finset.mem_filter, Finset.mem_Ico] at hx; exact ⟨x - m0, Finset.mem_range.mpr (by dsimp only [cnt]; split_ifs <;> omega), by omega⟩
          · intro j _; rfl
        · simp only [hmN, ↓reduceIte]
          rw [Finset.sum_eq_zero (fun j hj => by rw [Finset.mem_Ico] at hj; simp [show ¬(j ≤ Nh) by omega]), add_zero]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hrec.1, hsum_blk, add_assoc]; congr 1
        exact (Finset.sum_Ico_consecutive (f := fun j => if j ≤ Nh then max 0 (-divSteps ds (diffPow 4 delta0) j) else 0) (by omega) (by nlinarith))
      · intro j hj1 hj2 hjN
        by_cases hlt : j < m0 + L
        · have := hNN (j - m0) (by omega) (by omega); have heq : m0 + (j - m0) = j := by omega
          rw [heq] at this
          exact this
        · exact hrec.2.1 j (by omega) hj2 hjN
      · intro j hj1 hj2
        by_cases hlt : j < m0 + L
        · have := (hSUB (j - m0) (by omega) (by omega)).1; have heq : m0 + (j - m0) = j := by omega
          rw [heq] at this
          exact this
        · exact hrec.2.2.1 j (by omega) hj2
      · intro j hj1 hj2 h3
        by_cases hlt : j < m0 + L
        · have := (hSUB (j - m0) (by omega) (by omega)).2 (by omega); have heq : m0 + (j - m0) = j := by omega
          rw [heq] at this
          exact this
        · exact hrec.2.2.2 j (by omega) hj2 h3

theorem ladRunQuad_ok (ds : List ℕ) (R Ch Nh L W step blocks sOut : ℕ)
    (hW : 5 ≤ W) (hL : 5 ≤ L) (hR : 0 < R)
    (hcap : ((blocks * L + Ch) ^ 7) / (1024 * R) + 1 ≤ 2 ^ (W - 2))
    (hreq : ((blocks * L) ^ 7 + 3000000 * R) / (3000000 * R) ≤ 2 ^ (W - 2))
    (hds : ∀ d ∈ ds, 1 ≤ d ∧ d ≤ L)
    (hrun : ladRunQuad ds R Ch Nh L W step blocks = some sOut) :
    let h := divSteps ds (diffPow 4 delta0)
    (sOut : ℤ) = ∑ k ∈ Finset.range (blocks * L), (if k ≤ Nh then max 0 (-h k) else 0) ∧
    (∀ k < blocks * L, Nh < k → 0 ≤ h k) ∧
    (∀ k < blocks * L, 1024 * (R : ℤ) * h k ≤ ((k : ℤ) + (Ch : ℤ)) ^ 7) ∧
    (∀ k < blocks * L, 3000 ≤ k → ((k : ℤ) - 3000) ^ 7 ≤ 3000000 * (R : ℤ) * h k) := by
  have h := ladRunQuadGo_ok blocks 0 (ladInitCarries ds W) 0 sOut R Ch Nh L W step ds hW hL hR (Or.inl rfl)
    (by simpa using hcap) (by simpa using hreq) hds (carriesOk_init W (by omega) ds (diffPow 4 delta0)) hrun
  simp only [Nat.cast_zero, zero_add, Nat.Ico_zero_eq_range] at h
  exact ⟨h.1, fun k hk hN => h.2.1 k (by omega) hk hN, fun k hk => h.2.2.1 k (by omega) hk, fun k hk h3 => h.2.2.2 k (by omega) hk h3⟩

-- C25 sliced block runner soundness
theorem ladRunC25From_ok (rem : ℕ) :
    ∀ (m0 : ℕ) (cs cs' : List (ℕ × ℕ)) (L W : ℕ) (ds : List ℕ),
    32 ≤ W → 9 ≤ L → (m0 = 0 ∨ 9 ≤ m0) →
    (∀ d ∈ ds, 1 ≤ d ∧ d ≤ L) →
    carriesOk W ds (diffPow 8 delta0) m0 cs →
    ladRunC25From rem m0 cs L W = some cs' →
    let c := divSteps ds (diffPow 8 delta0)
    carriesOk W ds (diffPow 8 delta0) (m0 + rem * L) cs' ∧
    (∀ k, m0 ≤ k → k < m0 + rem * L → 3509 ≤ k → 0 < c k) ∧
    (∀ k, m0 ≤ k → k < m0 + rem * L → 4460 ≤ k → (202121521 : ℤ) < c k) := by
  induction rem with
  | zero =>
    intro m0 cs cs' L W ds _ _ _ _ hcs hrun
    simp only [ladRunC25From, Option.some.injEq] at hrun; subst hrun
    exact ⟨by simpa using hcs, fun k h1 h2 => by omega, fun k h1 h2 => by omega⟩
  | succ k ih =>
    intro m0 cs cs' L W ds hW hL hm0 hds hcs hrun
    unfold ladRunC25From at hrun
    cases hst : ladBlockDivSteps (ladBlockInitDiff8 m0 L W) cs L W 15 with
    | none => rw [hst] at hrun; simp at hrun
    | some p =>
      rcases p with ⟨v, cs1⟩
      rw [hst] at hrun
      by_cases hboth :
          ((if m0 + L ≤ 3509 then true else ladCheckGt v (if m0 ≤ 3509 then 3509 - m0 else 0) L L W 0) &&
           (if m0 + L ≤ 4460 then true else ladCheckGt v (if m0 ≤ 4460 then 4460 - m0 else 0) L L W 202121521)) = true
      swap; · simp only [hboth, ↓reduceIte] at hrun; cases hrun
      simp only [hboth, ↓reduceIte] at hrun
      simp only [Bool.and_eq_true] at hboth
      rcases hboth with ⟨hok1, hok2⟩
      have hv0 := ladBlockInitDiff8_ok m0 L W hL (by omega) hm0
      have ⟨hv, hcs1⟩ := ladBlockDivSteps_ok ds _ v L W 15 m0 cs cs1 (diffPow 8 delta0) (by omega) hds hv0 hcs hst
      have hadd : m0 + L + k * L = m0 + (k + 1) * L := by ring
      have hrec := ih (m0 + L) cs1 cs' L W ds hW hL (Or.inr (by omega)) hds hcs1 hrun
      rw [hadd] at hrec
      have hB_le : 202121521 + 1 ≤ 2 ^ (W - 2) := by
        have : 2 ^ 30 ≤ 2 ^ (W - 2) := Nat.pow_le_pow_right (by omega) (by omega); omega
      refine ⟨hrec.1, ?_, ?_⟩
      · intro j hj1 hj2 hj3
        by_cases hlt : j < m0 + L
        · have hnotle : ¬(m0 + L ≤ 3509) := by omega
          simp only [hnotle, ↓reduceIte] at hok1
          have := ladCheckGt_ok v (if m0 ≤ 3509 then 3509 - m0 else 0) L L W 0 (by omega) (by split_ifs <;> omega) le_rfl (by exact Nat.one_le_pow _ _ (by omega)) _ hv hok1 (j - m0) (by split_ifs <;> omega) (by omega)
          have heq : m0 + (j - m0) = j := by omega
          rw [heq] at this; linarith
        · exact hrec.2.1 j (by omega) hj2 hj3
      · intro j hj1 hj2 hj4
        by_cases hlt : j < m0 + L
        · have hnotle : ¬(m0 + L ≤ 4460) := by omega
          simp only [hnotle, ↓reduceIte] at hok2
          have := ladCheckGt_ok v (if m0 ≤ 4460 then 4460 - m0 else 0) L L W 202121521 (by omega) (by split_ifs <;> omega) le_rfl hB_le _ hv hok2 (j - m0) (by split_ifs <;> omega) (by omega)
          have heq : m0 + (j - m0) = j := by omega
          rw [heq] at this; exact this
        · exact hrec.2.2 j (by omega) hj2 hj4
