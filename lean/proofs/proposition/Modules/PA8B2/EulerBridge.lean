import PA8B2.Checker
import Mathlib.Combinatorics.Enumerative.Partition.Glaisher

def oddsLe (k n : ℕ) : Finset n.Partition :=
  (Nat.Partition.odds n).filter (fun p => ∀ x ∈ p.parts, x ≤ 2 * k - 1)

theorem mem_odds_iff (n : ℕ) (p : n.Partition) :
    p ∈ Nat.Partition.odds n ↔ ∀ x ∈ p.parts, ¬ Even x := by
  simp [Nat.Partition.odds, Nat.Partition.restricted]

theorem oddsLe_eq_odds (k n : ℕ) (hk : n ≤ 2 * k - 1) :
    oddsLe k n = Nat.Partition.odds n := by
  ext p
  simp only [oddsLe, Finset.mem_filter, and_iff_left_iff_imp]
  intro _ x hx
  have hle : x ≤ p.parts.sum := Multiset.le_sum_of_mem hx
  rw [p.parts_sum] at hle
  exact le_trans hle hk

theorem card_oddsLe_zero (n : ℕ) : ((oddsLe 0 n).card : ℤ) = delta0 n := by
  cases n with
  | zero =>
    let p0 : (0 : ℕ).Partition := ⟨0, by simp, by simp⟩
    have h : oddsLe 0 0 = {p0} := by
      ext p
      simp only [oddsLe, Finset.mem_filter, Finset.mem_singleton, mem_odds_iff]
      constructor
      · intro _
        ext : 1
        by_contra hne
        obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
        have hpos : 0 < x := p.parts_pos hx
        have hle : x ≤ p.parts.sum := Multiset.le_sum_of_mem hx
        rw [p.parts_sum] at hle
        omega
      · intro hp
        subst hp
        simp [p0]
    rw [h]
    simp [delta0]
  | succ m =>
    have h : oddsLe 0 (m + 1) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      simp only [oddsLe, Finset.mem_filter] at hp
      have hne : p.parts ≠ 0 := by
        intro h0
        have hs := p.parts_sum
        rw [h0] at hs
        simp at hs
      obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
      have hpos : 0 < x := p.parts_pos hx
      have hle : x ≤ 2 * 0 - 1 := hp.2 x hx
      omega
    rw [h]
    simp [delta0]

theorem card_oddsLe_succ (k n : ℕ) :
    ((oddsLe (k + 1) n).card : ℤ) =
      ((oddsLe k n).card : ℤ) +
        if 2 * k + 1 ≤ n then ((oddsLe (k + 1) (n - (2 * k + 1))).card : ℤ) else 0 := by
  set d := 2 * k + 1 with hd_def
  have hunion : oddsLe (k + 1) n = oddsLe k n ∪ (oddsLe (k + 1) n).filter (fun p => d ∈ p.parts) := by
    ext p
    simp only [oddsLe, Finset.mem_union, Finset.mem_filter, mem_odds_iff]
    constructor
    · rintro ⟨hodd, hle⟩
      by_cases hmem : d ∈ p.parts
      · exact Or.inr ⟨⟨hodd, hle⟩, hmem⟩
      · refine Or.inl ⟨hodd, fun x hx => ?_⟩
        have hxle := hle x hx
        have hxodd := hodd x hx
        have hxne : x ≠ d := fun h => hmem (h ▸ hx)
        have hx2 : x % 2 = 1 := by
          by_contra hmod
          apply hxodd
          exact ⟨x / 2, by omega⟩
        omega
    · rintro (⟨hodd, hle⟩ | ⟨⟨hodd, hle⟩, _⟩)
      · exact ⟨hodd, fun x hx => le_trans (hle x hx) (by omega)⟩
      · exact ⟨hodd, hle⟩
  have hdisj : Disjoint (oddsLe k n) ((oddsLe (k + 1) n).filter (fun p => d ∈ p.parts)) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [oddsLe, Finset.mem_filter] at hp1 hp2
    have hle := hp1.2 d hp2.2
    omega
  have hsplit' : (oddsLe (k + 1) n).card =
      (oddsLe k n).card + ((oddsLe (k + 1) n).filter (fun p => d ∈ p.parts)).card := by
    conv_lhs => rw [hunion]
    exact Finset.card_union_of_disjoint hdisj
  have hcast : ((oddsLe (k + 1) n).card : ℤ) =
      ((oddsLe k n).card : ℤ) + (((oddsLe (k + 1) n).filter (fun p => d ∈ p.parts)).card : ℤ) := by
    exact_mod_cast hsplit'
  rw [hcast]
  congr 1
  by_cases hdn : d ≤ n
  · simp only [hdn, ↓reduceIte]
    have hbij : ((oddsLe (k + 1) n).filter (fun p => d ∈ p.parts)).card =
        (oddsLe (k + 1) (n - d)).card := by
      refine Finset.card_bij
        (fun p hp =>
          { parts := p.parts.erase d
            parts_pos := fun hx => p.parts_pos (Multiset.mem_of_mem_erase hx)
            parts_sum := by
              have hmem : d ∈ p.parts := (Finset.mem_filter.mp hp).2
              have hsum := Multiset.sum_erase hmem
              rw [p.parts_sum] at hsum
              omega })
        ?_ ?_ ?_
      · intro p hp
        simp only [oddsLe, Finset.mem_filter, mem_odds_iff] at hp ⊢
        refine ⟨fun x hx => hp.1.1 x (Multiset.mem_of_mem_erase hx),
                fun x hx => hp.1.2 x (Multiset.mem_of_mem_erase hx)⟩
      · intro p1 hp1 p2 hp2 heq
        have h1 : d ∈ p1.parts := (Finset.mem_filter.mp hp1).2
        have h2 : d ∈ p2.parts := (Finset.mem_filter.mp hp2).2
        have hparts : p1.parts.erase d = p2.parts.erase d := congrArg Nat.Partition.parts heq
        ext : 1
        rw [← Multiset.cons_erase h1, ← Multiset.cons_erase h2, hparts]
      · intro q hq
        simp only [oddsLe, Finset.mem_filter, mem_odds_iff] at hq
        let p : n.Partition :=
          { parts := d ::ₘ q.parts
            parts_pos := by
              intro x hx
              rcases Multiset.mem_cons.mp hx with rfl | hxq
              · omega
              · exact q.parts_pos hxq
            parts_sum := by
              rw [Multiset.sum_cons, q.parts_sum]
              omega }
        refine ⟨p, ?_, ?_⟩
        · simp only [oddsLe, Finset.mem_filter, mem_odds_iff]
          refine ⟨⟨?_, ?_⟩, Multiset.mem_cons_self d q.parts⟩
          · intro x hx
            rcases Multiset.mem_cons.mp hx with rfl | hxq
            · rintro ⟨j, hj⟩; omega
            · exact hq.1 x hxq
          · intro x hx
            rcases Multiset.mem_cons.mp hx with rfl | hxq
            · omega
            · exact hq.2 x hxq
        · ext : 1
          exact Multiset.erase_cons_head d q.parts
    exact_mod_cast hbij
  · simp only [hdn, ↓reduceIte]
    have hempty : (oddsLe (k + 1) n).filter (fun p => d ∈ p.parts) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      have hmem : d ∈ p.parts := (Finset.mem_filter.mp hp).2
      have hle : d ≤ p.parts.sum := Multiset.le_sum_of_mem hmem
      rw [p.parts_sum] at hle
      exact hdn hle
    rw [hempty]
    simp

theorem card_oddsLe_eq_qSeq (k n : ℕ) : ((oddsLe k n).card : ℤ) = qSeq k n := by
  induction k generalizing n with
  | zero => exact card_oddsLe_zero n
  | succ k ih =>
    induction n using Nat.strongRecOn with
    | ind n ihn =>
      have hq : qSeq (k + 1) n = divStep (2 * k + 1) (qSeq k) n := by
        unfold qSeq
        change divSteps (oddPartsFrom1 k ++ [2 * k + 1]) delta0 n =
          divStep (2 * k + 1) (divSteps (oddPartsFrom1 k) delta0) n
        rw [divSteps_append]
        rfl
      rw [card_oddsLe_succ, hq]
      by_cases hdn : 2 * k + 1 ≤ n
      · simp only [hdn, ↓reduceIte]
        rw [divStep_eq_add (2 * k + 1) (qSeq k) n (by omega) hdn]
        rw [ih n]
        have hlt : n - (2 * k + 1) < n := by omega
        rw [ihn (n - (2 * k + 1)) hlt]
        have hq2 : qSeq (k + 1) (n - (2 * k + 1)) = divStep (2 * k + 1) (qSeq k) (n - (2 * k + 1)) := by
          unfold qSeq
          change divSteps (oddPartsFrom1 k ++ [2 * k + 1]) delta0 (n - (2 * k + 1)) =
            divStep (2 * k + 1) (divSteps (oddPartsFrom1 k) delta0) (n - (2 * k + 1))
          rw [divSteps_append]
          rfl
        rw [hq2]
      · simp only [hdn, ↓reduceIte, add_zero]
        rw [divStep_eq_of_lt (2 * k + 1) (qSeq k) n (by omega), ih n]

theorem card_distincts_eq_qSeq (k n : ℕ) (hk : n ≤ 2 * k - 1) :
    ((Nat.Partition.distincts n).card : ℤ) = qSeq k n := by
  rw [← Nat.Partition.card_odds_eq_card_distincts n]
  rw [← oddsLe_eq_odds k n hk]
  exact card_oddsLe_eq_qSeq k n
