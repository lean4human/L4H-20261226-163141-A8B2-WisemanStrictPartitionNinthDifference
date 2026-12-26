import Mathlib.Combinatorics.Enumerative.Partition.Basic

def strictPartitionDiff : ℕ → ℕ → ℤ
  | 0, m => ((Nat.Partition.distincts m).card : ℤ)
  | r + 1, m => strictPartitionDiff r (m + 1) - strictPartitionDiff r m

def wishpool_target_prop : Prop :=
  ∀ m : ℕ, strictPartitionDiff 9 m ≠ 0
