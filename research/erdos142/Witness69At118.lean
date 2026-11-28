import FormalConjectures.ErdosProblems.«142»
import Mathlib

/-!
# Five-term progression-free witness on the first 118 positive integers

Each bit position is its positive site number. For a given difference, five shifted
copies of the mask intersect precisely at the starts of fully selected progressions.
The maximal-cardinality and progression-free arguments below specialize those in
the Left to Solve reductions Erdos142.erdos_142.variants.lower.R2 (James Halldon)
and R2.H1.R1 (JamesSlash), respectively.
-/

namespace FiveProgressionWitness

private def sites : List ℕ :=
  [1, 2, 3, 6, 7, 8, 9, 12, 14, 16, 18, 19, 22, 23,
   24, 27, 28, 31, 33, 34, 36, 37, 39, 41, 42, 43, 44, 47,
   48, 49, 51, 53, 56, 58, 59, 61, 64, 66, 67, 68, 69, 72,
   73, 74, 76, 77, 78, 82, 84, 86, 89, 92, 94, 97, 98, 99,
   101, 105, 106, 107, 108, 110, 111, 112, 113, 115, 116, 117, 118]

private def mask : ℕ := 643158878507153789618540774278648782

private theorem list_agrees :
    sites.foldl (fun m i => m ||| (1 <<< i)) 0 = mask := by decide

private def chosen (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun n => mask.testBit n = true)

private def progressionMask (d : ℕ) : ℕ :=
  mask &&& (mask >>> d) &&& (mask >>> (2 * d)) &&&
    (mask >>> (3 * d)) &&& (mask >>> (4 * d))

private theorem empty_masks :
    ∀ t : Fin 29, progressionMask (1 + t.val) = 0 := by decide

private theorem no_progression {N : ℕ} (hN : N ≤ 118) :
    ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < 5, a + i * d ∈ chosen N := by
  rintro ⟨a, d, hd, hall⟩
  have inside (i : ℕ) (hi : i < 5) : a + i * d ∈ Finset.Icc 1 N :=
    (Finset.mem_filter.mp (hall i hi)).1
  have ha : 1 ≤ a := by simpa using (Finset.mem_Icc.mp (inside 0 (by decide))).1
  have hend := (Finset.mem_Icc.mp (inside 4 (by decide))).2
  have ht := empty_masks ⟨d - 1, by omega⟩
  change progressionMask (1 + (d - 1)) = 0 at ht
  rw [show 1 + (d - 1) = d by omega] at ht
  have bit (i : ℕ) (hi : i < 5) : mask.testBit (a + i * d) = true :=
    (Finset.mem_filter.mp (hall i hi)).2
  have b₀ : mask.testBit a = true := by simpa using bit 0 (by decide)
  have b₁ : mask.testBit (d + a) = true := by simpa [Nat.add_comm] using bit 1 (by decide)
  have b₂ : mask.testBit (2 * d + a) = true := by simpa [Nat.add_comm] using bit 2 (by decide)
  have b₃ : mask.testBit (3 * d + a) = true := by simpa [Nat.add_comm] using bit 3 (by decide)
  have b₄ : mask.testBit (4 * d + a) = true := by simpa [Nat.add_comm] using bit 4 (by decide)
  have hb : (progressionMask d).testBit a = false := by rw [ht, Nat.zero_testBit]
  simp [progressionMask, Nat.testBit_and, Nat.testBit_shiftRight, b₀, b₁, b₂, b₃, b₄] at hb

private theorem admissible {N : ℕ} (hN : N ≤ 118) :
    ((chosen N : Finset ℕ) : Set ℕ).IsAPOfLengthFree (5 : ℕ) := by
  intro T hsub hT
  obtain ⟨a, d, hcard, hterms⟩ := hT
  have hmem (i : ℕ) (hi : i < 5) : a + i * d ∈ T := by
    rw [hterms]
    exact ⟨i, by exact_mod_cast hi, by simp⟩
  have hd : 0 < d := by
    by_contra! hn
    have he : d = 0 := Nat.eq_zero_of_le_zero hn
    have hs : T = {a} := by
      apply Set.Subset.antisymm
      · rw [hterms, he]
        rintro _ ⟨i, -, rfl⟩
        simp
      · apply Set.singleton_subset_iff.mpr
        simpa using hmem 0 (by decide)
    rw [hs] at hcard
    norm_num at hcard
  exact (no_progression hN ⟨a, d, hd, fun i hi => hsub (hmem i hi)⟩).elim

private theorem cardinality_bound {N : ℕ} (hN : N ≤ 118) :
    (chosen N).card ≤ Erdos142.r 5 N := by
  unfold Erdos142.r Set.IsAPOfLengthFree.maxCard
  apply le_csSup
  · refine ⟨N, ?_⟩
    rintro _ ⟨U, hU, _, rfl⟩
    exact (Finset.card_mono hU).trans_eq (Nat.card_Icc 1 N)
  · exact ⟨chosen N, Finset.filter_subset _ _, admissible hN, rfl⟩

theorem lower_118 : 69 ≤ Erdos142.r 5 118 := by
  have hc : (chosen 118).card = 69 := by decide
  exact hc ▸ cardinality_bound (N := 118) (by decide)

theorem lower_117 : 68 ≤ Erdos142.r 5 117 := by
  have hc : (chosen 117).card = 68 := by decide
  exact hc ▸ cardinality_bound (N := 117) (by decide)

end FiveProgressionWitness
