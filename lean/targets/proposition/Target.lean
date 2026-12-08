import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Multiset.Bind
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.GroupTheory.Perm.Centralizer
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

open scoped BigOperators Classical

abbrev BouthatTripathi.PermutationPair (n : ℕ) := Equiv.Perm (Fin n) × Equiv.Perm (Fin n)
abbrev BouthatTripathi.PartitionPair (n : ℕ) := n.Partition × n.Partition

def BouthatTripathi.translation {G : Type*} [Group G] (a b : G) : Equiv.Perm G :=
  (Equiv.mulLeft a).trans (Equiv.mulRight b)

def BouthatTripathi.finPartition {n : ℕ} (g : Equiv.Perm (Fin n)) : n.Partition where
  parts := g.partition.parts
  parts_pos h := g.partition.parts_pos h
  parts_sum := g.partition.parts_sum.trans (Fintype.card_fin n)

def BouthatTripathi.partitionsOfPair {n : ℕ} (g : BouthatTripathi.PermutationPair n) :
    BouthatTripathi.PartitionPair n :=
  (BouthatTripathi.finPartition g.1, BouthatTripathi.finPartition g.2)

noncomputable def BouthatTripathi.uniformPairMass {n : ℕ} (event : BouthatTripathi.PermutationPair n → Prop) : ℚ :=
  ((Finset.univ.filter event).card : ℚ) / (n.factorial : ℚ) ^ 2

def BouthatTripathi.centralizerFactor {n : ℕ} (p : n.Partition) : ℕ :=
  let cycles := p.parts.filter (fun j => 2 ≤ j)
  (n - cycles.sum).factorial * cycles.prod *
    (∏ j ∈ cycles.toFinset, (cycles.count j).factorial)

noncomputable def BouthatTripathi.partitionPairWeight {n : ℕ} (p : BouthatTripathi.PartitionPair n) : ℚ :=
  (1 / (BouthatTripathi.centralizerFactor p.1 : ℚ)) *
    (1 / (BouthatTripathi.centralizerFactor p.2 : ℚ))

def BouthatTripathi.gcdCycleParts (d l : ℕ) : Multiset ℕ :=
  Multiset.replicate (Nat.gcd l d) (l / Nat.gcd l d)

private theorem BouthatTripathi.sum_gcdCycleParts (d : ℕ) (s : Multiset ℕ) :
    (s.bind (BouthatTripathi.gcdCycleParts d)).sum = s.sum := by
  induction s using Multiset.induction_on with
  | empty => rfl
  | cons l s ih =>
    rw [Multiset.cons_bind, Multiset.sum_add, Multiset.sum_cons, ih]
    congr 1
    simpa [BouthatTripathi.gcdCycleParts, Nat.mul_comm] using
      (Nat.div_mul_cancel (Nat.gcd_dvd_left l d))

def BouthatTripathi.gcdPowerPartition {n : ℕ} (p : n.Partition) (d : ℕ) : n.Partition where
  parts := p.parts.bind (BouthatTripathi.gcdCycleParts d)
  parts_pos := by
    intro k hk
    obtain ⟨l, hl, hk⟩ := Multiset.mem_bind.mp hk
    change k ∈ Multiset.replicate (Nat.gcd l d) (l / Nat.gcd l d) at hk
    rw [Multiset.eq_of_mem_replicate hk]
    exact Nat.div_pos (Nat.gcd_le_left d (p.parts_pos hl)) (Nat.gcd_pos_of_pos_left d (p.parts_pos hl))
  parts_sum := (BouthatTripathi.sum_gcdCycleParts d p.parts).trans p.parts_sum

noncomputable def BouthatTripathi.periodCount {α : Type*} [Fintype α] (φ : Equiv.Perm α) (j : ℕ) : ℕ :=
  letI : Fintype {x : α // Function.minimalPeriod (φ : α → α) x = j} := by
    classical exact inferInstance
  Fintype.card {x : α // Function.minimalPeriod (φ : α → α) x = j}

abbrev BouthatTripathi.FixedSizedSubsets {α : Type*} (φ : Equiv.Perm α) (k : ℕ) :=
  {s : Finset α // s.map φ.toEmbedding = s ∧ s.card = k}

abbrev BouthatTripathi.JointOutcome (n : ℕ) :=
  (Fin n.factorial → ℕ) × (Fin (n.factorial + 1) → ℕ)

noncomputable def BouthatTripathi.jointStatistics {n : ℕ} (g : BouthatTripathi.PermutationPair n) :
    BouthatTripathi.JointOutcome n :=
  let φ := BouthatTripathi.translation g.1 g.2
  (fun i => BouthatTripathi.periodCount φ (i.val + 1),
    fun k => Nat.card (BouthatTripathi.FixedSizedSubsets φ k.val))

noncomputable def BouthatTripathi.gcdFixedCount {n : ℕ} (p : BouthatTripathi.PartitionPair n) (d : ℕ) : ℕ :=
  let left := BouthatTripathi.gcdPowerPartition p.1 d
  let right := BouthatTripathi.gcdPowerPartition p.2 d
  if left = right then BouthatTripathi.centralizerFactor left else 0

noncomputable def BouthatTripathi.gcdPeriodInversion {n : ℕ} (p : BouthatTripathi.PartitionPair n) (j : ℕ) : ℤ :=
  ∑ d ∈ j.divisors, ArithmeticFunction.moebius (j / d) * (BouthatTripathi.gcdFixedCount p d : ℤ)

noncomputable def BouthatTripathi.gcdCycleCount {n : ℕ} (p : BouthatTripathi.PartitionPair n) (j : ℕ) : ℕ :=
  (BouthatTripathi.gcdPeriodInversion p j).toNat / j

noncomputable def BouthatTripathi.gcdPeriodVector {n : ℕ} (p : BouthatTripathi.PartitionPair n) (i : Fin n.factorial) : ℕ :=
  (BouthatTripathi.gcdPeriodInversion p (i.val + 1)).toNat

noncomputable def BouthatTripathi.gcdFixedSubsetCount {n : ℕ} (p : BouthatTripathi.PartitionPair n) (k : ℕ) : ℕ :=
  (∏ j ∈ Finset.Icc 1 n.factorial,
    ((1 : Polynomial ℕ) + Polynomial.X ^ j) ^ BouthatTripathi.gcdCycleCount p j).coeff k

noncomputable def BouthatTripathi.gcdJointStatistics {n : ℕ} (p : BouthatTripathi.PartitionPair n) :
    BouthatTripathi.JointOutcome n :=
  (BouthatTripathi.gcdPeriodVector p, fun k => BouthatTripathi.gcdFixedSubsetCount p k.val)

open BouthatTripathi

/-- The finite joint law, its marginals and the boundary identities in Bouthat–Tripathi Problem 1. -/
def wishpool_target_prop : Prop :=
  ∀ n : ℕ,
    (∀ (g : Equiv.Perm (Fin n)) (d : ℕ), 0 < d →
      gcdPowerPartition (finPartition g) d = finPartition (g ^ d)) ∧
    (∀ (g : PermutationPair n) (j : ℕ),
      gcdPeriodInversion (partitionsOfPair g) j = (periodCount (translation g.1 g.2) j : ℤ)) ∧
    (∀ p : PartitionPair n,
      (∀ j : ℕ, 0 ≤ gcdPeriodInversion p j ∧ (j : ℤ) ∣ gcdPeriodInversion p j) ∧
      (∀ j : ℕ, n.factorial < j → gcdPeriodInversion p j = 0) ∧
      (∑ j ∈ Finset.Icc 1 n.factorial, gcdPeriodInversion p j) = (n.factorial : ℤ)) ∧
    (∀ event : JointOutcome n → Prop,
      uniformPairMass (fun g => event (jointStatistics g)) =
        ∑ p ∈ Finset.univ.filter (fun p => event (gcdJointStatistics p)),
          partitionPairWeight p) ∧
    (∀ (a : Fin n.factorial → ℕ) (t : Fin (n.factorial + 1) → ℕ),
      uniformPairMass (fun g => jointStatistics g = (a, t)) =
        ∑ p ∈ Finset.univ.filter (fun p =>
          gcdPeriodVector p = a ∧ (fun k : Fin (n.factorial + 1) =>
            gcdFixedSubsetCount p k.val) = t),
          1 / ((centralizerFactor p.1 : ℚ) * (centralizerFactor p.2 : ℚ))) ∧
    (∀ a : Fin n.factorial → ℕ,
      uniformPairMass (fun g => (jointStatistics g).1 = a) =
        ∑ p ∈ Finset.univ.filter (fun p => gcdPeriodVector p = a), partitionPairWeight p) ∧
    (∀ (m : ℕ) (period a : Fin m → ℕ),
      uniformPairMass (fun (g : PermutationPair n) =>
          (fun i => periodCount (translation g.1 g.2) (period i)) = a) =
        ∑ p ∈ Finset.univ.filter (fun (p : PartitionPair n) =>
          (fun i => (gcdPeriodInversion p (period i)).toNat) = a),
          partitionPairWeight p) ∧
    (∀ t : Fin (n.factorial + 1) → ℕ,
      uniformPairMass (fun g => (jointStatistics g).2 = t) =
        ∑ p ∈ Finset.univ.filter (fun (p : PartitionPair n) =>
          (fun k : Fin (n.factorial + 1) => gcdFixedSubsetCount p k.val) = t),
          partitionPairWeight p) ∧
    (∀ (k : ℕ), k ≤ n.factorial → ∀ t : ℕ,
      uniformPairMass (fun (g : PermutationPair n) =>
          Nat.card (FixedSizedSubsets (translation g.1 g.2) k) = t) =
        ∑ p ∈ Finset.univ.filter (fun (p : PartitionPair n) => gcdFixedSubsetCount p k = t),
          partitionPairWeight p) ∧
    (∀ (g : PermutationPair n) (j : ℕ), n.factorial < j →
      periodCount (translation g.1 g.2) j = 0) ∧
    (∀ (p : PartitionPair n) (k : ℕ),
      gcdFixedSubsetCount p k =
        ∑ ρ : Nat.Partition k, ∏ j ∈ Finset.Icc 1 k,
          (gcdCycleCount p j).choose (ρ.parts.count j)) ∧
    (∀ (g : PermutationPair n) (k : ℕ),
      Nat.card (FixedSizedSubsets (translation g.1 g.2) k) =
        ∑ ρ : Nat.Partition k, ∏ j ∈ Finset.Icc 1 k,
          (gcdCycleCount (partitionsOfPair g) j).choose (ρ.parts.count j)) ∧
    (∀ p : PartitionPair n,
      gcdFixedSubsetCount p 0 = 1 ∧ gcdFixedSubsetCount p n.factorial = 1) ∧
    (∑ p : PartitionPair n, partitionPairWeight p) = 1 ∧
    (∑ outcome ∈ (Finset.univ : Finset (PartitionPair n)).image gcdJointStatistics,
      uniformPairMass (fun g => jointStatistics g = outcome)) = 1
